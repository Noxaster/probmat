package org.probmat.prob;

import java.io.IOException;
import java.io.InputStreamReader;
import java.io.Reader;
import java.io.StringReader;
import java.math.BigDecimal;
import java.math.MathContext;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.FutureTask;
import java.util.concurrent.Semaphore;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.DoubleAdder;

/**
 * External weighted and projected weighted model counting with d4 on MCC input.
 * See the README of the repository for the pinned source revision.
 * <p>
 * The binary comes from {@code -Dprobmat.counter} or the environment variable {@code PROBMAT_COUNTER}; without
 * either, or with the value {@code none}, the counter is off. Limits:
 * <ul>
 * <li>time: each call has a wall-clock limit ({@code -Dprobmat.counterSeconds}, default 10), and the calls together a
 * budget of seconds summed over calls ({@code -Dprobmat.counterTotalSeconds}, default 600). Calls reserve their
 * allowance after acquiring a process slot and return unused time on completion. Process startup and cleanup can
 * overrun the allowance; their time is charged before another waiting call is admitted;</li>
 * <li>processes: at most {@code -Dprobmat.counterProcesses} (default 2) run at once; further calls wait;</li>
 * <li>memory: the resident size of all processes together ({@code -Dprobmat.counterMemoryMb}, default
 * 8000, divided among the process slots), including observed descendants. {@code probmat.counterD4PageMb}
 * sets the cache allocation page size (default 64), not a total cache limit. A watchdog samples RSS once per second.</li>
 * <li>output: at most 1 MiB of decoded characters and 8 KiB per line, read through a bounded pipe.</li>
 * </ul>
 * A call that exceeds a limit is killed and returns no value.
 */
public final class ExternalCounter {

    /**
     * Counts within this distance of 1 are not turned into 1 - count. Results enter this API as doubles, so
     * 1 - count would keep too few correct digits; callers fall back to the bounds instead.
     */
    public static final double CANCELLATION = 1e-9;
    private static final double CALL_SECONDS = Double.parseDouble(System.getProperty("probmat.counterSeconds", "10"));
    private static final double TOTAL_SECONDS =
            Double.parseDouble(System.getProperty("probmat.counterTotalSeconds", "600"));
    private static final int PROCESSES = Integer.getInteger("probmat.counterProcesses", 2);
    private static final int D4_PAGE_MB = Integer.getInteger("probmat.counterD4PageMb", 64);
    private static final long MEMORY_KB = Integer.getInteger("probmat.counterMemoryMb", 8000) * 1024L / PROCESSES;
    private static final Semaphore SLOTS = new Semaphore(PROCESSES);
    static final int MAX_OUTPUT_CHARS = 1 << 20;
    static final int MAX_LINE_CHARS = 8 << 10;

    private static final AtomicLong CALLS = new AtomicLong();
    private static final AtomicLong SOLVED = new AtomicLong();
    private static final AtomicLong TIMEOUTS = new AtomicLong();
    private static final AtomicLong MEMORY_KILLS = new AtomicLong();
    private static final AtomicLong FAILURES = new AtomicLong();
    private static final DoubleAdder SECONDS = new DoubleAdder();
    private static double reservedSeconds;

    private ExternalCounter() {}

    /** The binary, read at every call so that a test can switch the counter off with {@code probmat.counter=none}. */
    private static String bin() {
        return System.getProperty("probmat.counter", System.getenv().getOrDefault("PROBMAT_COUNTER", "none"));
    }

    /** The name of the external backend, as written to result files. */
    public static String backend() {
        return "d4";
    }

    static List<String> command(String binary, Path input) {
        return List.of(binary, "--input", input.toString(), "--float", "true",
                "--output-format", "competition", "--cache-size-first-page",
                Long.toString(D4_PAGE_MB * 1024L * 1024L), "--cache-size-additional-page",
                Long.toString(D4_PAGE_MB * 1024L * 1024L));
    }

    /** Whether the counter is enabled and its binary exists. */
    public static boolean available() {
        String bin = bin();
        return !"none".equals(bin) && Files.isExecutable(Path.of(bin));
    }

    /** Whether the counter is available and time remains after reservations for running calls. */
    public static synchronized boolean withinBudget() {
        return available() && SECONDS.sum() + reservedSeconds < TOTAL_SECONDS;
    }

    private static synchronized double reserve(double requested) {
        double allowed = Math.min(requested, TOTAL_SECONDS - SECONDS.sum() - reservedSeconds);
        if (!(allowed > 0)) {
            return 0;
        }
        reservedSeconds += allowed;
        return allowed;
    }

    private static synchronized void release(double reserved, double elapsed) {
        reservedSeconds = Math.max(0, reservedSeconds - reserved);
        SECONDS.add(elapsed);
    }

    /** The wall-clock limit of one call, in seconds. */
    public static double callSeconds() {
        return CALL_SECONDS;
    }

    /**
     * The weighted model count of the CNF, projected onto its {@code c p show} variables when it has them; empty when
     * the counter is unavailable, fails, or exceeds the time limit or a memory limit.
     */
    public static OptionalDouble count(WeightedCnf cnf, boolean projected, double limitSeconds) {
        if (cnf.hasEmptyClause()) {
            return OptionalDouble.of(0);
        }
        if (cnf.variables() == 0) {
            return OptionalDouble.of(1);
        }
        if (!available() || limitSeconds <= 0) {
            return OptionalDouble.empty();
        }
        try {
            SLOTS.acquire();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return OptionalDouble.empty();
        }
        limitSeconds = reserve(limitSeconds);
        if (limitSeconds <= 0) {
            SLOTS.release();
            return OptionalDouble.empty();
        }
        CALLS.incrementAndGet();
        long t0 = System.nanoTime();
        long deadline = t0 + (long) (limitSeconds * 1e9);
        Path in = null;
        Process process = null;
        FutureTask<OptionalDouble> output = null;
        Set<ProcessHandle> descendants = new LinkedHashSet<>();
        try {
            in = Files.createTempFile("probmat-core", ".cnf");
            Files.writeString(in, cnf.dimacs(projected), StandardCharsets.US_ASCII);
            if (System.nanoTime() >= deadline) {
                TIMEOUTS.incrementAndGet();
                return OptionalDouble.empty();
            }
            Process p = new ProcessBuilder(command(bin(), in)).redirectErrorStream(true).start();
            process = p;
            output = new FutureTask<>(() -> {
                try (Reader reader = new InputStreamReader(p.getInputStream(), StandardCharsets.UTF_8)) {
                    return parse(reader);
                }
            });
            Thread reader = new Thread(output, "probmat-counter-output");
            reader.setDaemon(true);
            reader.start();
            long memoryCheck = t0 + TimeUnit.SECONDS.toNanos(1);
            while (true) {
                rememberDescendants(p, descendants);
                if (output.isDone()) {
                    output.get(); // Detect a reader failure even if the counter keeps running.
                }
                long left = deadline - System.nanoTime();
                if (left <= 0) {
                    TIMEOUTS.incrementAndGet();
                    return OptionalDouble.empty();
                }
                if (p.waitFor(Math.min(TimeUnit.MILLISECONDS.toNanos(50), left), TimeUnit.NANOSECONDS)) {
                    break;
                }
                if (System.nanoTime() >= memoryCheck) {
                    if (residentKb(p, descendants) > MEMORY_KB) {
                        MEMORY_KILLS.incrementAndGet();
                        return OptionalDouble.empty();
                    }
                    memoryCheck = System.nanoTime() + TimeUnit.SECONDS.toNanos(1);
                }
            }
            if (p.exitValue() != 0) {
                FAILURES.incrementAndGet();
                return OptionalDouble.empty();
            }
            OptionalDouble r = output.get(Math.max(1, deadline - System.nanoTime()), TimeUnit.NANOSECONDS);
            (r.isPresent() ? SOLVED : FAILURES).incrementAndGet();
            return r;
        } catch (IOException | ExecutionException e) {
            FAILURES.incrementAndGet();
            return OptionalDouble.empty();
        } catch (TimeoutException e) {
            TIMEOUTS.incrementAndGet();
            return OptionalDouble.empty();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            FAILURES.incrementAndGet();
            return OptionalDouble.empty();
        } finally {
            if (process != null) {
                stop(process, descendants);
            }
            if (output != null) {
                output.cancel(true);
            }
            delete(in);
            release(limitSeconds, (System.nanoTime() - t0) / 1e9);
            SLOTS.release();
        }
    }

    /** MCC result output from d4, or 0 for an unsatisfiable CNF. */
    static OptionalDouble parse(String output) {
        try {
            return parse(new StringReader(output));
        } catch (IOException e) {
            return OptionalDouble.empty();
        }
    }

    private static OptionalDouble parse(Reader reader) throws IOException {
        Output result = new Output();
        StringBuilder line = new StringBuilder();
        char[] buffer = new char[4096];
        int total = 0;
        for (int n; (n = reader.read(buffer)) != -1;) {
            total += n;
            if (total > MAX_OUTPUT_CHARS) {
                throw new IOException("counter output exceeds " + MAX_OUTPUT_CHARS + " characters");
            }
            for (int i = 0; i < n; i++) {
                if (buffer[i] == '\n') {
                    result.line(line.toString());
                    line.setLength(0);
                } else {
                    if (line.length() >= MAX_LINE_CHARS) {
                        throw new IOException("counter output line exceeds " + MAX_LINE_CHARS + " characters");
                    }
                    line.append(buffer[i]);
                }
            }
        }
        result.line(line.toString());
        return result.exact != null ? result.exact : result.unsat ? OptionalDouble.of(0.0) : OptionalDouble.empty();
    }

    private static final class Output {
        boolean unsat;
        OptionalDouble exact;

        void line(String line) {
            if (line.startsWith("s UNSATISFIABLE")) {
                unsat = true;
            }
            if ((exact == null || exact.isEmpty()) && line.startsWith("c s exact ")) {
                String[] f = line.trim().split("\\s+");
                try {
                    String number = f[f.length - 1];
                    int slash = number.indexOf('/');
                    BigDecimal count = slash < 0 ? new BigDecimal(number)
                            : new BigDecimal(number.substring(0, slash)).divide(
                                    new BigDecimal(number.substring(slash + 1)), MathContext.DECIMAL128);
                    double value = count.doubleValue();
                    if (value == 0 && count.signum() != 0) {
                        return;
                    }
                    exact = Double.isFinite(value) && value >= 0.0 ? OptionalDouble.of(value) : OptionalDouble.empty();
                } catch (NumberFormatException | ArithmeticException e) {
                    exact = OptionalDouble.empty();
                }
            }
        }
    }

    private static void rememberDescendants(Process p, Set<ProcessHandle> descendants) {
        p.descendants().forEach(descendants::add);
    }

    private static void stop(Process p, Set<ProcessHandle> descendants) {
        boolean interrupted = Thread.interrupted();
        try {
            long grace = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(200);
            // Kill leaves first so waiting parents can reap them before they are stopped too.
            do {
                rememberDescendants(p, descendants);
                for (ProcessHandle child : descendants) {
                    if (child.isAlive() && child.children().noneMatch(ProcessHandle::isAlive)) {
                        child.destroyForcibly();
                    }
                }
                if (p.waitFor(10, TimeUnit.MILLISECONDS)) {
                    break;
                }
            } while (System.nanoTime() < grace);
            if (p.isAlive()) {
                p.destroyForcibly();
                p.waitFor(1, TimeUnit.SECONDS);
            }
        } catch (InterruptedException e) {
            interrupted = true;
            p.destroyForcibly();
        } finally {
            descendants.forEach(child -> {
                if (child.isAlive()) {
                    child.destroyForcibly();
                }
            });
            if (interrupted) {
                Thread.currentThread().interrupt();
            }
        }
    }

    private static long residentKb(Process process, Set<ProcessHandle> descendants) {
        StringBuilder pids = new StringBuilder(Long.toString(process.pid()));
        for (ProcessHandle child : descendants) {
            if (child.isAlive()) {
                pids.append(',').append(child.pid());
            }
        }
        Process ps = null;
        try {
            ps = new ProcessBuilder("ps", "-o", "rss=", "-p", pids.toString()).redirectErrorStream(true)
                    .start();
            if (!ps.waitFor(200, TimeUnit.MILLISECONDS)) {
                return 0;
            }
            String s = new String(ps.getInputStream().readAllBytes(), StandardCharsets.US_ASCII).trim();
            long total = 0;
            if (!s.isEmpty()) {
                for (String value : s.split("\\s+")) {
                    total += Long.parseLong(value);
                }
            }
            return total;
        } catch (IOException | NumberFormatException e) {
            return 0;
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return 0;
        } finally {
            if (ps != null && ps.isAlive()) {
                ps.destroyForcibly();
            }
        }
    }

    private static void delete(Path f) {
        try {
            if (f != null) {
                Files.deleteIfExists(f);
            }
        } catch (IOException ignored) {
            // a leftover temporary file does no harm
        }
    }

    /** Calls, solved calls, timeouts, memory kills, failures and the seconds spent in calls, summed over threads. */
    public static Map<String, Number> statistics() {
        Map<String, Number> m = new LinkedHashMap<>();
        m.put("calls", CALLS.get());
        m.put("solved", SOLVED.get());
        m.put("timeouts", TIMEOUTS.get());
        m.put("memory_kills", MEMORY_KILLS.get());
        m.put("failures", FAILURES.get());
        m.put("seconds", SECONDS.sum());
        return m;
    }
}
