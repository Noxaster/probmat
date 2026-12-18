package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;
import org.probmat.prob.Probability;

/**
 * Bounds on Pr(phi | cons) when a part exceeds the budget of the expansions, against world enumeration. With a budget
 * of one step, a joint probability that needs a second Shannon step and the consistency of a chain of conflicts both
 * exceed it, while a single clause of bottom or a lineage clause that contains a clause of bottom stays within it.
 * A bounded part has Pr(lambda) above and 1 - (1 - Pr(lambda)) / Pr(cons_K) below, clamped at 0, and the parts
 * combine by the independent union of their ends.
 */
public class TestConditioningBounds {
    static final double EPS = 1e-12;

    static Triple t(String name) {
        return TestConflictComponents.triple(name);
    }

    /** The chain x0 x1 | x1 x2 | ... | x4 x5 of clauses of bottom, each x with probability 0.1. */
    static List<Set<Triple>> chain(Map<Triple, Double> p) {
        List<Set<Triple>> bottom = new ArrayList<>();
        for (int i = 0; i < 6; i++) {
            p.put(t("x" + i), 0.1);
            if (i > 0) {
                bottom.add(Set.of(t("x" + (i - 1)), t("x" + i)));
            }
        }
        return bottom;
    }

    /** {Pr(phi), Pr(cons over the given clauses of bottom), Pr(phi | cons)} by enumerating the worlds. */
    static double[] truth(List<Set<Triple>> lineage, List<Set<Triple>> bottom, Map<Triple, Double> p) {
        double[] w = TestConflictComponents.byWorlds(lineage, bottom, p);
        return new double[] {w[0], w[1], w[2] / w[1]};
    }

    /** The bounds of one part: Pr(lambda) above, 1 - (1 - Pr(lambda)) / Pr(cons_K) below, clamped at 0. */
    static double[] expected(double lambda, double cons) {
        return new double[] {Math.max(0.0, 1.0 - (1.0 - lambda) / cons), lambda};
    }

    static void assertBounds(double[] expected, double truth, Estimate e, String what) {
        assertEquals(Estimate.Method.BOUNDS, e.method(), what);
        assertEquals(expected[0], e.lower(), EPS, what + ": lower end");
        assertEquals(expected[1], e.upper(), EPS, what + ": upper end");
        assertTrue(e.lower() <= truth && truth <= e.upper(), what + ": " + truth + " outside " + e);
    }

    /** The joint needs a second Shannon step; the consistency of the single clause y needs one. */
    @Test
    public void onlyTheJointExceedsTheBudget() {
        Triple a = t("a");
        Triple b = t("b");
        Triple y = t("y");
        Map<Triple, Double> p = Map.of(a, 0.5, b, 0.4, y, 0.2);
        List<Set<Triple>> bottom = List.of(Set.of(y));
        List<Set<Triple>> lineage = List.of(Set.of(a, y), Set.of(a, b));
        ConflictComponents cc = new ConflictComponents(bottom, p::get, 1);
        assertEquals(Math.log(0.8), cc.logConsistency(0), EPS, "the consistency stays within the budget");
        assertThrows(NotComputed.class, () -> cc.conditional(lineage, () -> Double.NaN));
        double[] w = truth(lineage, bottom, p);
        assertEquals(0.2, w[2], EPS);
        assertBounds(expected(w[0], w[1]), w[2], cc.conditionalEstimate(lineage, () -> null), "a (y or b)");
        assertEquals(0.075, cc.conditionalEstimate(lineage, () -> null).lower(), EPS);
        assertEquals(0.26, cc.conditionalEstimate(lineage, () -> null).upper(), EPS);
    }

    /** The lineage clause contains a clause of bottom, so the joint is 0 at once; the chain exceeds the budget. */
    @Test
    public void onlyTheConsistencyExceedsTheBudget() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = chain(p);
        Triple z = t("z");
        p.put(z, 0.9);
        List<Set<Triple>> lineage = List.of(Set.of(t("x2"), t("x3"), z));
        ConflictComponents cc = new ConflictComponents(bottom, p::get, 1);
        assertThrows(NotComputed.class, () -> cc.logConsistency(0));
        assertThrows(NotComputed.class, () -> cc.logConsistency(0), "a component beyond the budget stays beyond it");
        assertThrows(NotComputed.class, () -> cc.conditional(lineage, () -> Double.NaN));
        double[] w = truth(lineage, bottom, p);
        assertEquals(0.0, w[2], 0.0);
        assertBounds(expected(w[0], w[1]), w[2], cc.conditionalEstimate(lineage, () -> null), "x2 x3 z");
    }

    /** Both exceed the budget, and the lower end is positive. */
    @Test
    public void bothExceedTheBudget() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = chain(p);
        Triple z = t("z");
        Triple w = t("w");
        p.put(z, 0.9);
        p.put(w, 0.8);
        List<Set<Triple>> lineage = List.of(Set.of(t("x2"), z), Set.of(t("x3"), w));
        ConflictComponents cc = new ConflictComponents(bottom, p::get, 1);
        double[] truth = truth(lineage, bottom, p);
        Estimate e = cc.conditionalEstimate(lineage, () -> null);
        assertBounds(expected(truth[0], truth[1]), truth[2], e, "x2 z or x3 w");
        assertTrue(e.lower() > 0.1, "lower end " + e.lower());
    }

    /** One part exact, one bounded: the ends combine by the independent union. */
    @Test
    public void exactAndBoundedPartsCombine() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> chain = chain(p);
        Triple z = t("z");
        Triple w = t("w");
        Triple u = t("u");
        Triple y1 = t("y1");
        Triple y2 = t("y2");
        p.put(z, 0.9);
        p.put(w, 0.8);
        p.put(u, 0.7);
        p.put(y1, 0.3);
        p.put(y2, 0.4);
        List<Set<Triple>> bottom = new ArrayList<>(chain);
        bottom.add(Set.of(y1, y2));
        List<Set<Triple>> first = List.of(Set.of(t("x2"), z), Set.of(t("x3"), w));
        List<Set<Triple>> second = List.of(Set.of(u, y1));
        List<Set<Triple>> lineage = new ArrayList<>(first);
        lineage.addAll(second);
        ConflictComponents cc = new ConflictComponents(bottom, p::get, 1);
        assertEquals(2, cc.size());
        double[] one = truth(first, chain, p);
        double[] two = truth(second, List.of(Set.of(y1, y2)), p);
        assertEquals(0.7 * 0.3 * 0.6 / 0.88, two[2], EPS);
        double[] b = expected(one[0], one[1]);
        double[] all = truth(lineage, bottom, p);
        Estimate e = cc.conditionalEstimate(lineage, () -> null);
        assertBounds(new double[] {Probability.union(b[0], two[2]), Probability.union(b[1], two[2])}, all[2], e,
                "two parts");
    }

    /** Within the budget the estimate is exact and equal to conditional, and the untouched estimate is passed on. */
    @Test
    public void withinTheBudgetTheEstimateIsTheConditionalProbability() {
        Map<Triple, Double> p = new HashMap<>();
        List<Set<Triple>> bottom = chain(p);
        Triple z = t("z");
        Triple w = t("w");
        Triple free = t("free");
        p.put(z, 0.9);
        p.put(w, 0.8);
        p.put(free, 0.25);
        List<Set<Triple>> lineage = List.of(Set.of(t("x2"), z), Set.of(t("x3"), w));
        ConflictComponents cc = new ConflictComponents(bottom, p::get);
        Estimate e = cc.conditionalEstimate(lineage, () -> null);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(cc.conditional(lineage, () -> Double.NaN), e.lower(), 0.0);
        assertEquals(truth(lineage, bottom, p)[2], e.lower(), EPS);
        Estimate untouched = Estimate.bounds(0.2, 0.3);
        assertEquals(untouched, cc.conditionalEstimate(List.of(Set.of(free)), () -> untouched));
    }

    /**
     * Random lineages over random conflicts with budgets of 0 to 3 steps: every estimate contains the conditional
     * probability, and an exact one equals it.
     */
    @Test
    public void randomBoundsContainTheConditionalProbability() {
        Random rnd = new Random(20261009);
        int bounded = 0;
        int exact = 0;
        for (int round = 0; round < 400; round++) {
            Map<Triple, Double> p = new HashMap<>();
            List<Triple> vars = new ArrayList<>();
            for (int i = 0; i < 9; i++) {
                Triple v = t("r" + round + "_" + i);
                p.put(v, 0.05 + 0.9 * rnd.nextDouble());
                vars.add(v);
            }
            List<Set<Triple>> bottom = new ArrayList<>();
            for (int i = 0, n = 1 + rnd.nextInt(5); i < n; i++) {
                bottom.add(Set.copyOf(sample(rnd, vars, 1 + rnd.nextInt(2))));
            }
            List<Set<Triple>> lineage = new ArrayList<>();
            for (int i = 0, n = 1 + rnd.nextInt(4); i < n; i++) {
                lineage.add(Set.copyOf(sample(rnd, vars, 1 + rnd.nextInt(3))));
            }
            double[] w = TestConflictComponents.byWorlds(lineage, bottom, p);
            if (w[1] <= 0.0) {
                continue;
            }
            double truth = w[2] / w[1];
            ConflictComponents cc = new ConflictComponents(bottom, p::get, rnd.nextInt(4));
            Estimate e = cc.conditionalEstimate(lineage, () -> Estimate.exact(w[0]));
            String what = "round " + round + ": " + lineage + " given not " + bottom;
            if (e.isExact()) {
                assertEquals(truth, e.lower(), 1e-9, what);
                exact++;
            } else {
                assertTrue(e.lower() <= truth + 1e-15 && truth <= e.upper() + 1e-15, what + ": " + truth + " outside "
                        + e);
                bounded++;
            }
        }
        assertTrue(bounded > 50 && exact > 50, "bounded " + bounded + ", exact " + exact);
    }

    private static List<Triple> sample(Random rnd, List<Triple> vars, int k) {
        List<Triple> pool = new ArrayList<>(vars);
        List<Triple> out = new ArrayList<>();
        while (out.size() < k) {
            out.add(pool.remove(rnd.nextInt(pool.size())));
        }
        return out;
    }
}
