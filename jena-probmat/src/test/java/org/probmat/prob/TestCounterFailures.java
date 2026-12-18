package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.BitSet;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.closure.CoreReliability;

public class TestCounterFailures {
    @TempDir
    Path temporary;

    private void counter(String output, int exit) throws IOException {
        Path script = Files.createTempFile(temporary, "counter-", ".sh");
        Files.writeString(script, "#!/bin/sh\nprintf 'c s exact " + output + "\\n'\nexit " + exit + "\n");
        assertTrue(script.toFile().setExecutable(true));
        System.setProperty("probmat.counter", script.toString());
    }

    private static void restore(String value) {
        if (value == null) {
            System.clearProperty("probmat.counter");
        } else {
            System.setProperty("probmat.counter", value);
        }
    }

    @Test
    public void rejectsNonFiniteAndNegativeCountsButAcceptsGeneralCountsAboveOne() {
        for (String invalid : List.of("NaN", "Infinity", "-Infinity", "-0.1")) {
            assertFalse(ExternalCounter.parse("c s exact " + invalid).isPresent());
        }
        assertEquals(2.0, ExternalCounter.parse("c s exact 2.0").orElseThrow());
    }

    @Test
    public void failedAndInvalidCounterResultsUseTheFallback() throws IOException {
        assumeTrue(Files.isExecutable(Path.of("/bin/sh")));
        String previous = System.getProperty("probmat.counter");
        try {
            WeightedCnf cnf = new WeightedCnf();
            cnf.clause(cnf.variable(0.5));
            List<BitSet> terms = List.of(BitSet.valueOf(new long[] {1}));
            for (String value : List.of("0.75", "NaN", "2.0")) {
                counter(value, value.equals("0.75") ? 9 : 0);
                if (!value.equals("2.0")) {
                    assertFalse(ExternalCounter.count(cnf, false, 2).isPresent());
                }
                Estimate e = DnfEstimator.beyondExact(terms, new double[] {0.5});
                assertEquals(0.5, e.lower(), 0);
                assertTrue(e.method() != Estimate.Method.EXTERNAL);
                assertFalse(CoreReliability.external(new int[][] {{0, 1}}, true, 0, 1, new double[] {0.5}, 2).isPresent());
            }
            counter("0.5", 0);
            assertEquals(Estimate.external(0.5), DnfEstimator.beyondExact(terms, new double[] {0.5}));
            counter("1.0", 0);
            assertEquals(1e-20, DnfEstimator.beyondExact(terms, new double[] {1e-20}).lower(), 1e-34);
            assertFalse(CoreReliability.external(new int[][] {{0, 1}}, true, 0, 1, new double[] {1e-20}, 2).isPresent());
        } finally {
            restore(previous);
        }
    }

    @Test
    public void countsNearOneUseTheReachabilityCheckOrTheFallback() throws IOException {
        assumeTrue(Files.isExecutable(Path.of("/bin/sh")));
        String previous = System.getProperty("probmat.counter");
        try {
            List<BitSet> terms = List.of(BitSet.valueOf(new long[] {1}));
            for (String value : List.of("0.999999999999999", "1.0000000000000004")) {
                counter(value, 0);
                Estimate e = DnfEstimator.beyondExact(terms, new double[] {1e-15});
                assertEquals(1e-15, e.lower(), 1e-29);
                assertTrue(e.method() != Estimate.Method.EXTERNAL);
                assertFalse(CoreReliability.external(new int[][] {{0, 1}}, true, 0, 1, new double[] {1e-15}, 2).isPresent());
                assertEquals(0.0, CoreReliability.external(new int[][] {{1, 0}}, true, 0, 1, new double[] {0.5}, 2).orElseThrow());
            }
            counter("0.999999", 0);
            assertEquals(Estimate.external(1.0 - 0.999999), DnfEstimator.beyondExact(terms, new double[] {1e-6}));
        } finally {
            restore(previous);
        }
    }
}
