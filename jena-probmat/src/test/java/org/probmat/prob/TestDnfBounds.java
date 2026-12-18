package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.math.BigDecimal;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;
import java.util.Random;

import org.junit.jupiter.api.Test;

/** The bounds of DnfBounds hold for every budget, tighten with more budget, and meet at the exact value. */
public class TestDnfBounds {
    static final long[] BUDGETS = {0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 1024, 4096};

    static List<BitSet> randomDnf(Random rnd, int vars, int terms, int maxLength) {
        List<BitSet> out = new ArrayList<>();
        for (int i = 0; i < terms; i++) {
            BitSet t = new BitSet();
            int len = 1 + rnd.nextInt(maxLength);
            for (int j = 0; j < len; j++) {
                t.set(rnd.nextInt(vars));
            }
            out.add(t);
        }
        return out;
    }

    /** Probabilities in (0, 1), with an occasional certain or impossible variable. */
    static double[] randomP(Random rnd, int vars) {
        double[] p = new double[vars];
        for (int v = 0; v < vars; v++) {
            double r = rnd.nextDouble();
            p[v] = r < 0.05 ? 1.0 : r < 0.08 ? 0.0 : 0.05 + 0.9 * rnd.nextDouble();
        }
        return p;
    }

    /** Pr(DNF) by summing over all worlds. */
    static double byWorlds(List<BitSet> terms, double[] p) {
        double total = 0;
        for (long mask = 0; mask < (1L << p.length); mask++) {
            double w = 1;
            for (int v = 0; v < p.length; v++) {
                w *= ((mask >>> v) & 1) != 0 ? p[v] : 1 - p[v];
            }
            BitSet world = BitSet.valueOf(new long[] {mask});
            for (BitSet t : terms) {
                BitSet missing = (BitSet) t.clone();
                missing.andNot(world);
                if (missing.isEmpty()) {
                    total += w;
                    break;
                }
            }
        }
        return total;
    }

    @Test
    public void boundsHoldAndTightenWithTheBudget() {
        Random rnd = new Random(7);
        int cut = 0;
        for (int round = 0; round < 300; round++) {
            int vars = 3 + rnd.nextInt(10);
            List<BitSet> terms = randomDnf(rnd, vars, 1 + rnd.nextInt(10), 1 + rnd.nextInt(4));
            double[] p = randomP(rnd, vars);
            double exact = byWorlds(terms, p);
            Estimate previous = null;
            for (long b : BUDGETS) {
                Estimate e = DnfBounds.estimate(terms, p, b);
                assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-12,
                        "round " + round + ", budget " + b + ": " + e + " vs " + exact);
                if (previous != null) {
                    assertTrue(e.lower() >= previous.lower() - 1e-12 && e.upper() <= previous.upper() + 1e-12,
                            "round " + round + ", budget " + b + ": " + e + " looser than " + previous);
                }
                if (e.method() == Estimate.Method.BOUNDS) {
                    cut++;
                }
                previous = e;
            }
            Estimate full = DnfBounds.estimate(terms, p, 1_000_000);
            assertEquals(Estimate.Method.EXACT, full.method(), "round " + round);
            assertEquals(exact, full.lower(), 1e-12, "round " + round);
            assertEquals(ExactDnf.probability(terms, p), full.lower(), 1e-12, "round " + round);
        }
        assertTrue(cut > 100, "small budgets leave bounds: " + cut);
    }

    @Test
    public void termBoundsOfTwoOverlappingTerms() {
        List<BitSet> terms = List.of(BitSet.valueOf(new long[] {0b011}), BitSet.valueOf(new long[] {0b101}));
        double[] p = {0.5, 0.5, 0.5};
        Estimate e = DnfBounds.estimate(terms, p, 0);
        assertEquals(Estimate.Method.BOUNDS, e.method());
        assertEquals(0.25, e.lower(), 1e-15);
        assertEquals(1 - 0.75 * 0.75, e.upper(), 1e-15);
        assertEquals(0.375, DnfBounds.estimate(terms, p, 10).lower(), 1e-15);
    }

    @Test
    public void disjointTermsAreExactWithoutExpansion() {
        List<BitSet> terms = List.of(BitSet.valueOf(new long[] {0b0011}), BitSet.valueOf(new long[] {0b1100}));
        double[] p = {0.9, 0.8, 0.7, 0.6};
        Estimate e = DnfBounds.estimate(terms, p, 0);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(1 - (1 - 0.72) * (1 - 0.42), e.lower(), 1e-15);
    }

    private static BitSet term(int... variables) {
        BitSet result = new BitSet();
        for (int v : variables) {
            result.set(v);
        }
        return result;
    }

    private static void encloses(Estimate estimate, BigDecimal exact) {
        assertTrue(new BigDecimal(estimate.lower()).compareTo(exact) <= 0, estimate + " above " + exact);
        assertTrue(new BigDecimal(estimate.upper()).compareTo(exact) >= 0, estimate + " below " + exact);
    }

    @Test
    public void boundsIncludeRoundingInAnExactlyEvaluatedComponent() {
        for (double input : new double[] {0.9, 1e-10}) {
            double[] p = new double[73];
            Arrays.fill(p, input);
            p[70] = p[71] = p[72] = 1e-100;
            BitSet longTerm = new BitSet();
            longTerm.set(0, 70);
            List<BitSet> terms = List.of(longTerm, term(70, 71), term(70, 72));
            BigDecimal a = new BigDecimal(input).pow(70);
            BigDecimal b = new BigDecimal(1e-100);
            BigDecimal other = b.multiply(b.add(b).subtract(b.multiply(b)));
            BigDecimal exact = a.add(BigDecimal.ONE.subtract(a).multiply(other));
            Estimate e = DnfBounds.estimate(terms, p, 1);
            assertEquals(Estimate.Method.BOUNDS, e.method());
            encloses(e, exact);
        }
    }

    @Test
    public void boundedResultsEncloseExactWorldSumsWithoutTolerance() {
        Random random = new Random(71);
        int bounded = 0;
        for (int round = 0; round < 25; round++) {
            int n = 7;
            double[] p = randomP(random, n);
            List<BitSet> terms = randomDnf(random, n, 9, 4);
            BigDecimal exact = BigDecimal.ZERO;
            for (int mask = 0; mask < (1 << n); mask++) {
                BitSet world = BitSet.valueOf(new long[] {mask});
                boolean holds = terms.stream().anyMatch(t -> {
                    BitSet absent = (BitSet) t.clone();
                    absent.andNot(world);
                    return absent.isEmpty();
                });
                if (holds) {
                    BigDecimal weight = BigDecimal.ONE;
                    for (int v = 0; v < n; v++) {
                        BigDecimal chance = new BigDecimal(p[v]);
                        weight = weight.multiply(world.get(v) ? chance : BigDecimal.ONE.subtract(chance));
                    }
                    exact = exact.add(weight);
                }
            }
            for (long budget : new long[] {0, 1, 2, 3}) {
                Estimate e = DnfBounds.estimate(terms, p, budget);
                if (e.method() == Estimate.Method.BOUNDS) {
                    encloses(e, exact);
                    bounded++;
                } else {
                    assertEquals(exact.doubleValue(), e.lower(), 1e-14);
                }
            }
        }
        assertTrue(bounded > 10);
    }

    /**
     * The approximation of Olteanu, Huang and Koch: from a budget too small for the exact value, the restarts with
     * four times the budget stop with bounds that contain the exact value and lie at most 2 epsilon apart, or finish.
     */
    @Test
    public void approximationContainsTheValueWithinTwoEpsilon() {
        Random rnd = new Random(20261010);
        int approximated = 0;
        for (int round = 0; round < 300; round++) {
            int vars = 8 + rnd.nextInt(10);
            List<BitSet> terms = randomDnf(rnd, vars, 6 + rnd.nextInt(20), 4);
            double[] p = randomP(rnd, vars);
            double exact = byWorlds(terms, p);
            Estimate e = DnfBounds.approximate(terms, p, 1, 1L << 20);
            assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-12, "round " + round + ": " + e
                    + " vs " + exact);
            assertTrue(e.hasValue(), "round " + round + ": " + e);
            assertTrue(Math.abs(e.value() - exact) <= Estimate.EPSILON + 1e-12, "round " + round);
            if (e.method() == Estimate.Method.APPROX) {
                approximated++;
            }
        }
        assertTrue(approximated > 0, "some DNF stops before the exact value");
    }
}
