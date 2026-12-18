package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Optional;
import java.util.OptionalDouble;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.prob.Estimate;

/**
 * The estimates of Pr(f | cons) on every fact of the small dataset and of Pr(cons) on every instance. With the default
 * budget they are exact and equal {@link ProbMatEngine#conditionalProbability} and {@link ProbMatEngine#consistency}.
 * With a budget of zero or one expansion step, the conditioning of most touched facts and the consistency of most
 * instances exceed it, and every interval contains the value of truth.json.
 */
public class TestDatasetConditioningBounds {
    static final double EPS = 1e-9;

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    /** An engine built while -Dprobmat.condBudget is the given value, or unset for null. */
    static ProbMatEngine engine(Instance inst, String budget) {
        String before = System.getProperty("probmat.condBudget");
        try {
            if (budget == null) {
                System.clearProperty("probmat.condBudget");
            } else {
                System.setProperty("probmat.condBudget", budget);
            }
            return TestDatasetConditioning.engine(inst);
        } finally {
            if (before == null) {
                System.clearProperty("probmat.condBudget");
            } else {
                System.setProperty("probmat.condBudget", before);
            }
        }
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void withinTheBudgetTheEstimateIsTheConditionalProbability(Instance inst) {
        ProbMatEngine e = engine(inst, null);
        for (Fact f : inst.truth().facts().values()) {
            OptionalDouble c = e.conditionalProbability(f.triple());
            Optional<Estimate> est = e.conditionalEstimate(f.triple());
            assertEquals(c.isPresent(), est.isPresent(), inst + ": " + f.triple());
            if (c.isPresent()) {
                assertTrue(est.get().isExact(), inst + ": " + f.triple() + " is " + est.get());
                assertEquals(c.getAsDouble(), est.get().lower(), 0.0, inst + ": " + f.triple());
            }
        }
    }

    /** {facts with a defined Pr(f | cons), of which bounded} with the given budget. */
    static int[] check(Instance inst, String budget) {
        ProbMatEngine e = engine(inst, budget);
        int defined = 0;
        int bounded = 0;
        for (Fact f : inst.truth().facts().values()) {
            Optional<Estimate> est = e.conditionalEstimate(f.triple());
            String what = inst + ", budget " + budget + ": Pr(" + f.triple() + " | cons)";
            if (f.prCond() == null) {
                assertTrue(est.isEmpty(), what + " is undefined");
                continue;
            }
            defined++;
            Estimate x = est.orElseThrow();
            if (x.isExact()) {
                assertEquals(f.prCond(), x.lower(), EPS, what);
            } else {
                bounded++;
                assertTrue(x.lower() <= f.prCond() + EPS && f.prCond() <= x.upper() + EPS,
                        what + " = " + f.prCond() + " outside " + x);
            }
        }
        return new int[] {defined, bounded};
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void beyondTheBudgetTheBoundsContainTheConditionalProbability(Instance inst) {
        check(inst, "0");
        check(inst, "1");
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void withinTheBudgetTheConsistencyEstimateIsExact(Instance inst) {
        ProbMatEngine e = engine(inst, null);
        Estimate est = e.consistencyEstimate();
        assertTrue(est.isExact(), inst + ": " + est);
        assertEquals(e.consistency(), est.lower(), 0.0, inst.toString());
        double[] log10 = e.log10ConsistencyBounds();
        assertEquals(e.log10Consistency(), log10[0], 0.0, inst.toString());
        assertEquals(e.log10Consistency(), log10[1], 0.0, inst.toString());
    }

    /** Whether the estimate of Pr(cons) with the given budget is bounded; it contains Pr(cons) of truth.json. */
    static boolean checkConsistency(Instance inst, String budget) {
        ProbMatEngine e = engine(inst, budget);
        double truth = inst.truth().prCons();
        Estimate est = e.consistencyEstimate();
        double[] log10 = e.log10ConsistencyBounds();
        String what = inst + ", budget " + budget + ": Pr(cons) = " + truth;
        if (truth == 0.0) {
            assertEquals(Estimate.exact(0.0), est, what);
            assertEquals(Double.NEGATIVE_INFINITY, log10[0], 0.0, what);
            assertEquals(Double.NEGATIVE_INFINITY, log10[1], 0.0, what);
            return false;
        }
        assertTrue(est.lower() <= truth + EPS && truth <= est.upper() + EPS, what + " outside " + est);
        double t = Math.log10(truth);
        assertTrue(log10[0] <= t + EPS && t <= log10[1] + EPS,
                what + ": log10 " + t + " outside [" + log10[0] + ", " + log10[1] + "]");
        if (est.isExact()) {
            assertEquals(truth, est.lower(), EPS, what);
        }
        return !est.isExact();
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void beyondTheBudgetTheConsistencyBoundsContainTheTruth(Instance inst) {
        checkConsistency(inst, "0");
        checkConsistency(inst, "1");
    }

    @Test
    public void consistencyCoverage() {
        int zero = 0;
        int one = 0;
        int withConflicts = 0;
        for (Instance inst : SmallDataset.instances()) {
            zero += checkConsistency(inst, "0") ? 1 : 0;
            one += checkConsistency(inst, "1") ? 1 : 0;
            ProbMatEngine e = engine(inst, null);
            withConflicts += e.consistent() && e.conflicts().size() > 0 ? 1 : 0;
        }
        System.out.println("instances with conflicts: " + withConflicts + "; Pr(cons) bounded with budget 0: " + zero
                + ", with budget 1: " + one);
        assertEquals(withConflicts, zero, "a budget of zero steps bounds every instance with a component");
        assertTrue(one > 0 && one <= zero, zero + " and " + one);
    }

    @Test
    public void coverage() {
        int[] zero = new int[2];
        int[] one = new int[2];
        for (Instance inst : SmallDataset.instances()) {
            int[] z = check(inst, "0");
            int[] o = check(inst, "1");
            zero[0] += z[0];
            zero[1] += z[1];
            one[0] += o[0];
            one[1] += o[1];
        }
        System.out.println("facts with Pr(f | cons) defined: " + zero[0] + "; bounded with budget 0: " + zero[1]
                + ", with budget 1: " + one[1]);
        assertTrue(zero[1] > 0 && one[1] > 0 && one[1] <= zero[1], zero[1] + " and " + one[1]);
    }
}
