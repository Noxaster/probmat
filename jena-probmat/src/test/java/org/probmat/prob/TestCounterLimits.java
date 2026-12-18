package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.OptionalDouble;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicReference;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

public class TestCounterLimits {
    @TempDir
    Path temporary;

    private void counter(String body) throws IOException {
        assumeTrue(Files.isExecutable(Path.of("/bin/sh")));
        Path script = Files.createTempFile(temporary, "counter-", ".sh");
        Files.writeString(script, "#!/bin/sh\n" + body + "\n");
        assertTrue(script.toFile().setExecutable(true));
        System.setProperty("probmat.counter", script.toString());
    }

    private static void restore(String previous) {
        if (previous == null) {
            System.clearProperty("probmat.counter");
        } else {
            System.setProperty("probmat.counter", previous);
        }
    }

    private static WeightedCnf cnf() {
        WeightedCnf cnf = new WeightedCnf();
        cnf.clause(cnf.variable(0.5));
        return cnf;
    }

    @Test
    public void boundedParserConsumesTheWholeOutput() {
        assertEquals(0.5, ExternalCounter.parse("c comment\r\nc s exact 0.5").orElseThrow());
        assertEquals(0.0, ExternalCounter.parse("s UNSATISFIABLE\n").orElseThrow());
        assertFalse(ExternalCounter.parse("c s exact 0.5\n" + "x".repeat(ExternalCounter.MAX_LINE_CHARS + 1)).isPresent());
        assertFalse(ExternalCounter.parse("c s exact 0.5\n" + "c\n".repeat(ExternalCounter.MAX_OUTPUT_CHARS / 2)).isPresent());
    }

    @Test
    @Timeout(10)
    public void oversizedOutputFallsBackAndTheNextCallStillWorks() throws IOException {
        String previous = System.getProperty("probmat.counter");
        try {
            counter("printf 'c s exact 0.5\\n'\nhead -c 33554432 /dev/zero");
            assertFalse(ExternalCounter.count(cnf(), false, 2).isPresent());
            counter("printf 'c s exact 0.5\\n'");
            assertEquals(0.5, ExternalCounter.count(cnf(), false, 2).orElseThrow());
        } finally {
            restore(previous);
        }
    }

    private Path sleepingCounter() throws IOException {
        Path pid = temporary.resolve("child.pid");
        String quoted = "'" + pid.toString().replace("'", "'\"'\"'") + "'";
        counter("sleep 30 &\nprintf '%s' \"$!\" > " + quoted + "\nwait");
        return pid;
    }

    private static ProcessHandle child(Path pid) throws IOException {
        return ProcessHandle.of(Long.parseLong(Files.readString(pid).trim())).orElse(null);
    }

    private static void assertStopped(Path pid) throws Exception {
        ProcessHandle child = child(pid);
        long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(2);
        while (child != null && child.isAlive() && System.nanoTime() < deadline) {
            Thread.sleep(10);
        }
        assertTrue(child == null || !child.isAlive(), "counter child must not survive cleanup");
    }

    private static void cleanup(Path pid) throws IOException {
        if (pid != null && Files.exists(pid) && Files.size(pid) > 0) {
            ProcessHandle child = child(pid);
            if (child != null && child.isAlive()) {
                child.destroyForcibly();
            }
        }
    }

    @Test
    @Timeout(10)
    public void timeoutKillsTheCounterChild() throws Exception {
        String previous = System.getProperty("probmat.counter");
        Path pid = null;
        try {
            pid = sleepingCounter();
            assertFalse(ExternalCounter.count(cnf(), false, 0.5).isPresent());
            assertStopped(pid);
        } finally {
            cleanup(pid);
            restore(previous);
        }
    }

    @Test
    @Timeout(10)
    public void timeoutAlsoKillsAGrandchild() throws Exception {
        String previous = System.getProperty("probmat.counter");
        Path pid = null;
        try {
            pid = sleepingCounter();
            Path inner = Path.of(System.getProperty("probmat.counter"));
            counter("'" + inner.toString().replace("'", "'\"'\"'") + "' &\nwait");
            assertFalse(ExternalCounter.count(cnf(), false, 0.5).isPresent());
            assertStopped(pid);
        } finally {
            cleanup(pid);
            restore(previous);
        }
    }

    @Test
    @Timeout(10)
    public void interruptionKillsTheCounterChildAndPreservesTheInterrupt() throws Exception {
        String previous = System.getProperty("probmat.counter");
        Path pid = null;
        Thread worker = null;
        AtomicReference<OptionalDouble> result = new AtomicReference<>();
        AtomicReference<Throwable> failure = new AtomicReference<>();
        AtomicBoolean interrupted = new AtomicBoolean();
        try {
            pid = sleepingCounter();
            worker = new Thread(() -> {
                try {
                    result.set(ExternalCounter.count(cnf(), false, 5));
                    interrupted.set(Thread.currentThread().isInterrupted());
                } catch (Throwable e) {
                    failure.set(e);
                }
            });
            worker.start();
            long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(3);
            while ((!Files.exists(pid) || Files.size(pid) == 0) && System.nanoTime() < deadline) {
                Thread.sleep(10);
            }
            assertTrue(Files.exists(pid) && Files.size(pid) > 0, "counter started its child");
            worker.interrupt();
            worker.join(3000);
            assertFalse(worker.isAlive());
            assertNull(failure.get());
            assertEquals(OptionalDouble.empty(), result.get());
            assertTrue(interrupted.get());
            assertStopped(pid);
        } finally {
            if (worker != null && worker.isAlive()) {
                worker.interrupt();
                worker.join(3000);
            }
            cleanup(pid);
            restore(previous);
        }
    }
}
