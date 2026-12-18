package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import org.junit.jupiter.api.Test;

public class TestD4Counter {
    @Test
    public void readsRationalIntegerAndScientificResults() {
        assertEquals(0.58, ExternalCounter.parse("c s exact arb frac 29/50").orElseThrow());
        String large = "9".repeat(400);
        assertEquals(1.0, ExternalCounter.parse("c s exact arb frac " + large + "/" + large).orElseThrow());
        assertEquals(2, ExternalCounter.parse("c s exact arb int 2").orElseThrow());
        assertEquals(1.25e-80, ExternalCounter.parse("c s exact quadruple int 1.25e-80").orElseThrow());
        assertEquals(0.25, ExternalCounter.parse("c s exact arb frac 1/0\nc s exact arb prec-sci 0.25").orElseThrow());
        assertFalse(ExternalCounter.parse("c s exact arb frac -1/2").isPresent());
        assertFalse(ExternalCounter.parse("c s exact arb prec-sci 1e-999").isPresent());
    }

    @Test
    public void usesCompetitionOutputAndCachePages() {
        Path file = Path.of("input.cnf");
        List<String> d4 = ExternalCounter.command("d4", file);
        assertEquals("d4", ExternalCounter.backend());
        assertEquals("input.cnf", d4.get(d4.indexOf("--input") + 1));
        assertEquals("competition", d4.get(d4.indexOf("--output-format") + 1));
        assertEquals("true", d4.get(d4.indexOf("--float") + 1));
        assertEquals(d4.get(d4.indexOf("--cache-size-first-page") + 1),
                d4.get(d4.indexOf("--cache-size-additional-page") + 1));
    }

    @Test
    public void constantsDoNotStartAProcess() {
        long calls = ExternalCounter.statistics().get("calls").longValue();
        WeightedCnf cnf = new WeightedCnf();
        assertEquals(1, ExternalCounter.count(cnf, false, 1).orElseThrow());
        assertEquals(1, ExternalCounter.count(cnf, true, 1).orElseThrow());
        cnf.variable(0.4);
        cnf.clause();
        assertEquals(0, ExternalCounter.count(cnf, true, 1).orElseThrow());
        assertEquals(calls, ExternalCounter.statistics().get("calls").longValue());
    }

    @Test
    public void projectionDoesNotCountAuxiliaryWitnessesTwice() {
        TestExternalCounter.assumeCounter();
        WeightedCnf cnf = new WeightedCnf();
        int fact = cnf.variable(0.3);
        int witness = cnf.variable();
        cnf.show(fact);
        cnf.clause(fact, witness);
        assertEquals(1.0, ExternalCounter.count(cnf, true, 10).orElseThrow(), 1e-12);
        assertEquals(1.3, ExternalCounter.count(cnf, false, 10).orElseThrow(), 1e-12);
    }

    @Test
    public void emptyProjectionCountsOnlySatisfiability() {
        TestExternalCounter.assumeCounter();
        WeightedCnf cnf = new WeightedCnf();
        cnf.clause(cnf.variable(0.3));
        assertEquals(1.0, ExternalCounter.count(cnf, true, 10).orElseThrow(), 1e-12);
        assertEquals(0.3, ExternalCounter.count(cnf, false, 10).orElseThrow(), 1e-12);
        cnf.clause(-1);
        assertEquals(0.0, ExternalCounter.count(cnf, true, 10).orElseThrow());
    }

    @Test
    public void projectedCnfAgreesWithExistentialWorldEnumeration() {
        TestExternalCounter.assumeCounter();
        Random random = new Random(701);
        long solved = ExternalCounter.statistics().get("solved").longValue();
        for (int trial = 0; trial < 80; trial++) {
            int facts = 1 + random.nextInt(4);
            int auxiliaries = 1 + random.nextInt(3);
            WeightedCnf cnf = new WeightedCnf();
            double[] p = new double[facts];
            for (int i = 0; i < facts; i++) {
                p[i] = (1 + random.nextInt(9)) / 10.0;
                cnf.show(cnf.variable(p[i]));
            }
            for (int i = 0; i < auxiliaries; i++) {
                cnf.variable();
            }
            List<int[]> clauses = new ArrayList<>();
            for (int i = random.nextInt(12); i > 0; i--) {
                int[] clause = new int[1 + random.nextInt(3)];
                for (int j = 0; j < clause.length; j++) {
                    int v = 1 + random.nextInt(facts + auxiliaries);
                    clause[j] = random.nextBoolean() ? v : -v;
                }
                clauses.add(clause);
                cnf.clause(clause);
            }
            double expected = 0;
            for (int world = 0; world < (1 << facts); world++) {
                boolean exists = false;
                for (int witness = 0; witness < (1 << auxiliaries) && !exists; witness++) {
                    int assignment = world | (witness << facts);
                    exists = clauses.stream().allMatch(c -> satisfied(c, assignment));
                }
                if (exists) {
                    double weight = 1;
                    for (int i = 0; i < facts; i++) {
                        weight *= (world & (1 << i)) != 0 ? p[i] : 1 - p[i];
                    }
                    expected += weight;
                }
            }
            assertEquals(expected, ExternalCounter.count(cnf, true, 10).orElseThrow(), 1e-12, "trial " + trial);
        }
        assertEquals(solved + 80, ExternalCounter.statistics().get("solved").longValue());
    }

    private static boolean satisfied(int[] clause, int assignment) {
        for (int literal : clause) {
            if (((assignment & (1 << (Math.abs(literal) - 1))) != 0) == (literal > 0)) {
                return true;
            }
        }
        return false;
    }
}
