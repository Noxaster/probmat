package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.util.Set;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Estimate;

/**
 * The estimate of the core back end leaves every fact of the small dataset as it was: the store computes all of them
 * exactly, so the estimate is exact and equals the probability of truth.json.
 */
public class TestDatasetEstimates {
    static final double EPS = 1e-9;
    static final Set<String> PLANS = Set.of("safe", "guarded", "lineage", "closure");

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    static int check(Instance inst) {
        ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
        e.prepareEstimates();
        int n = 0;
        for (Fact f : inst.truth().facts().values()) {
            if (!PLANS.contains(f.plan())) {
                continue;
            }
            Estimate est = e.estimate(f.triple());
            assertEquals(Estimate.Method.EXACT, est.method(), inst + ": " + f.triple());
            assertEquals(f.pr(), est.lower(), EPS, inst + ": " + f.triple());
            assertEquals(e.probability(f.triple()), est.lower(), 0.0, inst + ": " + f.triple());
            n++;
        }
        return n;
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void estimatesAreTheExactProbabilities(Instance inst) {
        check(inst);
    }

    @Test
    public void coverage() {
        int n = all().mapToInt(TestDatasetEstimates::check).sum();
        assertEquals(1465, n, "facts with a safe, guarded, lineage or closure plan in the small dataset "
                + "(1071 in the first nine families, 394 in the reach family)");
    }
}
