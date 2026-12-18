package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.util.BitSet;
import java.util.List;
import java.util.OptionalDouble;
import java.util.Random;

import org.junit.jupiter.api.Test;

/**
 * The selected external counter on a negated DNF agrees with world enumeration. Tests that run the counter are
 * skipped when it is not installed.
 */
public class TestExternalCounter {

    static void assumeCounter() {
        assumeTrue(ExternalCounter.available(), "the external counter is not installed");
    }

    @Test
    public void parsesCompetitionOutput() {
        assertEquals(0.135, ExternalCounter.parse("c o x\ns SATISFIABLE\nc s exact double prec-sci 0.135\n")
                .getAsDouble(), 1e-15);
        assertEquals(1.25e-30, ExternalCounter.parse("c s exact double prec-sci 1.25e-30\n").getAsDouble(), 1e-45);
        assertEquals(0.0, ExternalCounter.parse("s UNSATISFIABLE\n").getAsDouble());
        assertFalse(ExternalCounter.parse("c o killed\n").isPresent());
    }

    @Test
    public void negatedDnfCountsAgreeWithEnumeration() {
        assumeCounter();
        Random rnd = new Random(11);
        int external = 0;
        for (int round = 0; round < 60; round++) {
            int vars = 3 + rnd.nextInt(12);
            List<BitSet> terms = TestDnfBounds.randomDnf(rnd, vars, 1 + rnd.nextInt(12), 1 + rnd.nextInt(5));
            double[] p = TestDnfBounds.randomP(rnd, vars);
            long solved = ExternalCounter.statistics().get("solved").longValue();
            Estimate e = DnfEstimator.beyondExact(terms, p);
            double exact = TestDnfBounds.byWorlds(terms, p);
            assertTrue(e.isExact(), "round " + round + ": " + e);
            assertEquals(exact, e.lower(), 1e-9, "round " + round);
            if (exact > 1e-8 && exact < 1 - 1e-8) {
                assertEquals(Estimate.Method.EXTERNAL, e.method(), "round " + round);
                assertEquals(solved + 1, ExternalCounter.statistics().get("solved").longValue(), "round " + round);
                external++;
            }
        }
        assertTrue(external > 0, "the cases must exercise successful external counts");
    }

    @Test
    public void withoutTheCounterTheEstimateIsBounded() {
        Random rnd = new Random(12);
        String old = System.getProperty("probmat.counter");
        System.setProperty("probmat.counter", "none");
        try {
            assertFalse(ExternalCounter.available());
            for (int round = 0; round < 50; round++) {
                int vars = 3 + rnd.nextInt(10);
                List<BitSet> terms = TestDnfBounds.randomDnf(rnd, vars, 1 + rnd.nextInt(10), 1 + rnd.nextInt(4));
                double[] p = TestDnfBounds.randomP(rnd, vars);
                Estimate e = DnfEstimator.beyondExact(terms, p);
                double exact = TestDnfBounds.byWorlds(terms, p);
                assertTrue(e.method() != Estimate.Method.EXTERNAL, "round " + round);
                assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-12, "round " + round + ": " + e);
            }
        } finally {
            if (old == null) {
                System.clearProperty("probmat.counter");
            } else {
                System.setProperty("probmat.counter", old);
            }
        }
    }

    /** A random cubic multigraph on n vertices, as the non-reachability CNF from vertex 0 to vertex 1. */
    static WeightedCnf hardCnf(int n, long seed) {
        Random rnd = new Random(seed);
        int[] stubs = new int[3 * n];
        for (int i = 0; i < stubs.length; i++) {
            stubs[i] = i / 3;
        }
        for (int i = stubs.length - 1; i > 0; i--) {
            int j = rnd.nextInt(i + 1);
            int x = stubs[i];
            stubs[i] = stubs[j];
            stubs[j] = x;
        }
        WeightedCnf cnf = new WeightedCnf();
        int[] reach = new int[n];
        for (int v = 0; v < n; v++) {
            reach[v] = cnf.variable();
        }
        cnf.clause(reach[0]);
        cnf.clause(-reach[1]);
        for (int i = 0; i + 1 < stubs.length; i += 2) {
            int e = cnf.variable(0.3 + 0.4 * rnd.nextDouble());
            cnf.show(e);
            cnf.clause(-e, -reach[stubs[i]], reach[stubs[i + 1]]);
            cnf.clause(-e, -reach[stubs[i + 1]], reach[stubs[i]]);
        }
        return cnf;
    }

    @Test
    public void theTimeLimitStopsTheCounter() {
        assumeCounter();
        long timeouts = ExternalCounter.statistics().get("timeouts").longValue();
        long t0 = System.nanoTime();
        OptionalDouble r = ExternalCounter.count(hardCnf(400, 3), true, 0.5);
        double seconds = (System.nanoTime() - t0) / 1e9;
        assertFalse(r.isPresent(), "a random cubic graph on 400 vertices within 0.5 s");
        assertTrue(seconds < 5, seconds + " s");
        assertEquals(timeouts + 1, ExternalCounter.statistics().get("timeouts").longValue());
    }
}
