package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/**
 * For every fact with plan=guarded, the data guard agrees with guard_holds, and the probability
 * comes from the star plan where the guard holds and from the recorded lineage where it fails.
 */
public class TestDatasetGuards {
    static final double EPS = 1e-9;

    static Stream<Instance> guardedInstances() {
        return SmallDataset.instances("guarded", "mixed");
    }

    static ProbMatEngine engine(Instance inst) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("guardedInstances")
    public void guardedFactsMatchTruth(Instance inst) {
        ProbMatEngine e = engine(inst);
        for (Fact f : inst.truth().facts().values()) {
            if (!f.plan().equals("guarded")) {
                continue;
            }
            assertEquals(f.guardHolds(), e.guardHolds(f.triple()), inst + ": guard of " + f.triple());
            assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": " + f.triple());
        }
    }

    @Test
    public void bothBranchesAreExercised() {
        int holds = 0;
        int fails = 0;
        int matched = 0;
        for (Instance inst : guardedInstances().toList()) {
            ProbMatEngine e = engine(inst);
            for (Fact f : inst.truth().facts().values()) {
                if (f.plan().equals("guarded")) {
                    if (e.guardHolds(f.triple())) {
                        holds++;
                    } else {
                        fails++;
                    }
                    if (Math.abs(e.probability(f.triple()) - f.pr()) <= EPS) {
                        matched++;
                    }
                }
            }
        }
        assertEquals(holds + fails, matched);
        assertTrue(holds > 0 && fails > 0, holds + " facts pass their guard, " + fails + " fail it");
    }
}
