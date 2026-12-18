package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.OptionalDouble;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

public class TestCounterResources {
    @TempDir
    Path temporary;

    private static String java() {
        return Path.of(System.getProperty("java.home"), "bin", "java").toString();
    }

    private static String classpath() {
        return System.getProperty("surefire.test.class.path", System.getProperty("java.class.path"));
    }

    private void run(String mode, int processes, double seconds, int memoryMb) throws Exception {
        assumeTrue(Files.isExecutable(Path.of("/bin/sh")));
        Path log = temporary.resolve(mode + ".log");
        Process child = new ProcessBuilder(java(), "-Xmx128m", "-Dprobmat.counterProcesses=" + processes,
                "-Dprobmat.counterTotalSeconds=" + seconds, "-Dprobmat.counterMemoryMb=" + memoryMb,
                "-cp", classpath(), TestCounterResources.class.getName(), mode, temporary.toString())
                .redirectErrorStream(true).redirectOutput(log.toFile()).start();
        try {
            assertTrue(child.waitFor(20, TimeUnit.SECONDS), "resource probe timed out");
            assertEquals(0, child.exitValue(), Files.readString(log));
        } finally {
            child.descendants().forEach(ProcessHandle::destroyForcibly);
            child.destroyForcibly();
        }
    }

    @Test
    @Timeout(25)
    public void queuedCallsRecheckAndRespectTheRemainingBudget() throws Exception {
        run("queued", 1, 0.4, 1024);
    }

    @Test
    @Timeout(25)
    public void concurrentCallsDoNotSpendTheSameBudgetTwice() throws Exception {
        run("parallel", 2, 0.4, 1024);
    }

    @Test
    @Timeout(25)
    public void completedAndFailedCallsReturnUnusedReservations() throws Exception {
        run("released", 1, 5, 1024);
    }

    @Test
    @Timeout(25)
    public void memoryLimitIncludesCounterChildren() throws Exception {
        assumeTrue(Files.isDirectory(Path.of("/proc")));
        run("memory", 1, 10, 64);
    }

    private static String quote(String value) {
        return "'" + value.replace("'", "'\"'\"'") + "'";
    }

    private static Path counter(Path root, String body) throws Exception {
        Path script = Files.createTempFile(root, "counter-", ".sh");
        Files.writeString(script, "#!/bin/sh\n" + body + "\n");
        assertTrue(script.toFile().setExecutable(true));
        System.setProperty("probmat.counter", script.toString());
        return script;
    }

    private static WeightedCnf cnf() {
        WeightedCnf cnf = new WeightedCnf();
        cnf.clause(cnf.variable(0.5));
        return cnf;
    }

    private static void queued(Path root) throws Exception {
        Path starts = root.resolve("starts");
        counter(root, "printf 'started\\n' >> " + quote(starts.toString())
                + "\nsleep 2\nprintf 'c s exact 0.5\\n'");
        assertTrue(ExternalCounter.withinBudget());
        ExecutorService pool = Executors.newFixedThreadPool(6);
        CountDownLatch ready = new CountDownLatch(6);
        CountDownLatch start = new CountDownLatch(1);
        List<Future<OptionalDouble>> results = new ArrayList<>();
        try {
            for (int i = 0; i < 6; i++) {
                results.add(pool.submit(() -> {
                    ready.countDown();
                    start.await();
                    return ExternalCounter.count(cnf(), false, 5);
                }));
            }
            assertTrue(ready.await(3, TimeUnit.SECONDS));
            start.countDown();
            for (Future<OptionalDouble> result : results) {
                assertFalse(result.get(8, TimeUnit.SECONDS).isPresent());
            }
            assertEquals(1, Files.readAllLines(starts).size());
            assertEquals(1, ExternalCounter.statistics().get("calls").longValue());
            assertEquals(1, ExternalCounter.statistics().get("timeouts").longValue());
            assertFalse(ExternalCounter.withinBudget());
            assertFalse(ExternalCounter.count(cnf(), false, 5).isPresent());
            assertEquals(1, ExternalCounter.statistics().get("calls").longValue());
        } finally {
            start.countDown();
            pool.shutdownNow();
            assertTrue(pool.awaitTermination(3, TimeUnit.SECONDS));
        }
    }

    private static void released(Path root) throws Exception {
        for (int i = 0; i < 3; i++) {
            counter(root, "exit 9");
            assertFalse(ExternalCounter.count(cnf(), false, 5).isPresent());
            counter(root, "printf 'c s exact 0.5\\n'");
            assertEquals(0.5, ExternalCounter.count(cnf(), false, 5).orElseThrow());
        }
        assertEquals(3, ExternalCounter.statistics().get("solved").longValue());
        assertEquals(3, ExternalCounter.statistics().get("failures").longValue());
        assertTrue(ExternalCounter.withinBudget());
    }

    private static void memory(Path root) throws Exception {
        Path pid = root.resolve("child.pid");
        counter(root, quote(java()) + " -Xmx128m -cp " + quote(classpath()) + " "
                + TestCounterResources.class.getName() + " allocate &\nprintf '%s' \"$!\" > "
                + quote(pid.toString()) + "\nwait");
        try {
            assertFalse(ExternalCounter.count(cnf(), false, 8).isPresent());
            assertEquals(1, ExternalCounter.statistics().get("memory_kills").longValue());
            assertEquals(0, ExternalCounter.statistics().get("timeouts").longValue());
            long child = Long.parseLong(Files.readString(pid));
            long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(2);
            while (ProcessHandle.of(child).map(ProcessHandle::isAlive).orElse(false) && System.nanoTime() < deadline) {
                Thread.sleep(10);
            }
            assertFalse(ProcessHandle.of(child).map(ProcessHandle::isAlive).orElse(false));
        } finally {
            if (Files.exists(pid) && Files.size(pid) > 0) {
                ProcessHandle.of(Long.parseLong(Files.readString(pid))).ifPresent(ProcessHandle::destroyForcibly);
            }
        }
    }

    public static void main(String[] args) throws Exception {
        switch (args[0]) {
            case "queued", "parallel" -> queued(Path.of(args[1]));
            case "released" -> released(Path.of(args[1]));
            case "memory" -> memory(Path.of(args[1]));
            case "allocate" -> {
                byte[] bytes = new byte[80 * 1024 * 1024];
                for (int i = 0; i < bytes.length; i += 4096) {
                    bytes[i] = 1;
                }
                Thread.sleep(4000);
                System.out.println("c touched " + bytes[bytes.length - 4096]);
                System.out.println("c s exact 0.5");
            }
            default -> throw new IllegalArgumentException(args[0]);
        }
    }
}
