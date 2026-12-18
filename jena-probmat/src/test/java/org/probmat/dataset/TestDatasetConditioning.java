package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.OptionalDouble;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/**
 * Pr(cons) of every instance, and Pr(f | cons) of every fact, conditioned only on the groups of bottom
 * that the fact's relation touches. Where Pr(cons) = 0, the conditional probability is reported as undefined. For
 * facts that touch a group, conditioning on all groups gives the same value, so the untouched groups cancel.
 */
public class TestDatasetConditioning {
    static final double EPS = 1e-9;

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    static ProbMatEngine engine(Instance inst) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    record Counts(int facts, int changed, int confined) {}

    static Counts check(Instance inst) {
        ProbMatEngine e = engine(inst);
        Truth truth = inst.truth();
        assertEquals(truth.prCons(), e.consistency(), EPS, inst + ": Pr(cons)");
        int changed = 0;
        int confined = 0;
        for (Fact f : truth.facts().values()) {
            OptionalDouble c = e.conditionalProbability(f.triple());
            if (f.prCond() == null) {
                assertTrue(c.isEmpty(), inst + ": Pr(" + f.triple() + " | cons) is undefined");
                continue;
            }
            assertEquals(f.prCond(), c.getAsDouble(), EPS, inst + ": Pr(" + f.triple() + " | cons)");
            if (Math.abs(f.prCond() - f.pr()) > EPS) {
                changed++;
            }
            if (!f.conditioning().equals("none")) {
                assertEquals(c.getAsDouble(), e.conditionalProbability(f.triple(), e.allGroups()).getAsDouble(), EPS,
                        inst + ": conditioning on all groups of bottom changes Pr(" + f.triple() + " | cons)");
                confined++;
            }
        }
        return new Counts(truth.facts().size(), changed, confined);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void conditionalProbabilitiesMatchTruth(Instance inst) {
        check(inst);
    }

    @Test
    public void zeroConsistencyIsReported() {
        Instance inst = new Instance("conditioning", "pr-cons-zero");
        ProbMatEngine e = engine(inst);
        assertEquals(0.0, e.consistency(), 0.0);
        for (Fact f : inst.truth().facts().values()) {
            assertTrue(e.conditionalProbability(f.triple()).isEmpty(), f.triple().toString());
        }
    }

    @Test
    public void coverage() {
        int facts = 0;
        int changed = 0;
        int confined = 0;
        for (Instance inst : SmallDataset.instances()) {
            Counts c = check(inst);
            facts += c.facts();
            changed += c.changed();
            confined += c.confined();
        }
        System.out.println("facts: " + facts + ", changed by conditioning: " + changed
                + ", touching a group and checked against all groups: " + confined);
        assertEquals(1465, facts, "1071 in the first nine families and 394 in the reach family");
        assertTrue(changed > 0 && confined > 0);
    }
}
