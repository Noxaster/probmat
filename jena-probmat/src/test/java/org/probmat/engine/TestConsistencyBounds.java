package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.math.BigDecimal;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;

/**
 * Bounds on Pr(cons) when components of bottom exceed the budget of their expansions, against world enumeration: the
 * single clause y stays within a budget of one step, the chain x0 x1 | ... | x4 x5 exceeds it, and both exceed a
 * budget of zero steps. Below the range of a double the bounds hold in log10.
 */
public class TestConsistencyBounds {
    static final double EPS = 1e-12;

    /** The chain of {@link TestConditioningBounds#chain} and the single clause y with probability 0.2. */
    static List<Set<Triple>> bottom(Map<Triple, Double> p) {
        List<Set<Triple>> bottom = new ArrayList<>(TestConditioningBounds.chain(p));
        Triple y = TestConditioningBounds.t("y");
        p.put(y, 0.2);
        bottom.add(Set.of(y));
        return bottom;
    }

    static double enumerated(List<Set<Triple>> bottom, Map<Triple, Double> p) {
        return TestConflictComponents.byWorlds(List.of(), bottom, p)[1];
    }

    /** Pr(cons) exactly, over the exact values of the double probabilities, by enumerating the worlds. */
    static BigDecimal exactly(List<Set<Triple>> bottom, Map<Triple, Double> p) {
        List<Triple> vars = new ArrayList<>(new LinkedHashSet<>(bottom.stream().flatMap(Set::stream).toList()));
        BigDecimal cons = BigDecimal.ZERO;
        for (long w = 0; w < 1L << vars.size(); w++) {
            Set<Triple> world = new HashSet<>();
            BigDecimal weight = BigDecimal.ONE;
            for (int i = 0; i < vars.size(); i++) {
                BigDecimal q = new BigDecimal(p.get(vars.get(i)));
                if ((w >> i & 1) == 1) {
                    world.add(vars.get(i));
                    weight = weight.multiply(q);
                } else {
                    weight = weight.multiply(BigDecimal.ONE.subtract(q));
                }
            }
            if (bottom.stream().noneMatch(world::containsAll)) {
                cons = cons.add(weight);
            }
        }
        return cons;
    }

    static void assertContainsExactly(BigDecimal truth, Estimate e, String what) {
        assertTrue(new BigDecimal(e.lower()).compareTo(truth) <= 0 && truth.compareTo(new BigDecimal(e.upper())) <= 0,
                what + ": " + truth + " outside " + e);
    }

    /** The enumerated truth carries the rounding of a sum over the worlds, hence the tolerance EPS. */
    static void assertContains(double truth, Estimate e, double[] log10, String what) {
        assertEquals(Estimate.Method.BOUNDS, e.method(), what);
        assertTrue(e.lower() <= truth + EPS && truth - EPS <= e.upper(), what + ": " + truth + " outside " + e);
        assertTrue(e.upper() - e.lower() < 1e-12, what + ": " + e + " is wider than the expansion of each component");
        double t = Math.log10(truth);
        assertTrue(log10[0] <= t + EPS && t - EPS <= log10[1], what + ": log10 " + t + " outside [" + log10[0] + ", "
                + log10[1] + "]");
        assertEquals(Math.log10(e.lower()), log10[0], 1e-12, what + ": the lower ends agree");
        assertEquals(Math.log10(e.upper()), log10[1], 1e-12, what + ": the upper ends agree");
    }

    @Test
    public void withinTheBudgetTheEstimateIsExact() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = bottom(p);
        ConflictComponents cc = new ConflictComponents(bottom, p::get);
        assertEquals(2, cc.size());
        Estimate e = cc.consistencyEstimate();
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(cc.consistency(), e.lower(), 0.0);
        assertEquals(enumerated(bottom, p), e.lower(), EPS);
        assertArrayEquals(new double[] {cc.log10Consistency(), cc.log10Consistency()}, cc.log10ConsistencyBounds(),
                0.0);
    }

    @Test
    public void oneComponentExceedsTheBudget() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = bottom(p);
        ConflictComponents cc = new ConflictComponents(bottom, p::get, 1);
        int beyond = 0;
        for (int c = 0; c < cc.size(); c++) {
            try {
                cc.logConsistency(c);
            } catch (NotComputed e) {
                beyond++;
            }
        }
        assertEquals(1, beyond, "the chain exceeds the budget, the single clause does not");
        assertThrows(NotComputed.class, cc::consistency, "consistency() stays exact or not computed");
        assertContains(enumerated(bottom, p), cc.consistencyEstimate(), cc.log10ConsistencyBounds(), "budget 1");
        assertContainsExactly(exactly(bottom, p), cc.consistencyEstimate(), "budget 1");
    }

    @Test
    public void everyComponentExceedsTheBudget() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = bottom(p);
        ConflictComponents cc = new ConflictComponents(bottom, p::get, 0);
        for (int c = 0; c < cc.size(); c++) {
            int component = c;
            assertThrows(NotComputed.class, () -> cc.logConsistency(component));
        }
        assertContains(enumerated(bottom, p), cc.consistencyEstimate(), cc.log10ConsistencyBounds(), "budget 0");
        assertContainsExactly(exactly(bottom, p), cc.consistencyEstimate(), "budget 0");
    }

    /** 400 components x_i with p = 0.9: Pr(cons) = 0.1^400, below the smallest double. */
    @Test
    public void belowTheSmallestDoubleTheBoundsHoldInLog10() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = new ArrayList<>();
        for (int i = 0; i < 400; i++) {
            Triple x = TestConditioningBounds.t("u" + i);
            p.put(x, 0.9);
            bottom.add(Set.of(x));
        }
        double truth = 400 * Math.log10(1.0 - 0.9);
        ConflictComponents exact = new ConflictComponents(bottom, p::get);
        assertEquals(Estimate.exact(0.0), exact.consistencyEstimate(), "the exact value underflows as consistency()");
        double[] e = exact.log10ConsistencyBounds();
        assertEquals(e[0], e[1], 0.0);
        assertEquals(truth, e[0], 1e-9);

        ConflictComponents cc = new ConflictComponents(bottom, p::get, 0);
        Estimate b = cc.consistencyEstimate();
        assertEquals(Estimate.Method.BOUNDS, b.method());
        assertEquals(0.0, b.lower(), 0.0);
        assertTrue(b.upper() > 0.0 && b.upper() < 1e-300, b.toString());
        double[] log10 = cc.log10ConsistencyBounds();
        assertTrue(log10[0] <= truth + 1e-9 && truth - 1e-9 <= log10[1], log10[0] + ", " + log10[1]);
        assertTrue(log10[1] - log10[0] < 1e-9, log10[0] + ", " + log10[1]);
    }

    @Test
    public void aCertainClauseGivesZero() {
        Triple a = TestConditioningBounds.t("a");
        Triple k = TestConditioningBounds.t("k");
        Map<Triple, Double> p = Map.of(a, 0.5, k, 1.0);
        ConflictComponents cc = new ConflictComponents(List.of(Set.of(a), Set.of(k)), p::get, 0);
        assertEquals(Estimate.exact(0.0), cc.consistencyEstimate());
        assertArrayEquals(new double[] {Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY},
                cc.log10ConsistencyBounds(), 0.0);
    }
}
