package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Optional;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;

/**
 * A lineage beyond the term cap gets sound bounds instead of no value. With a cap of one term, every recorded lineage
 * with two or more terms is incomplete; its estimate keeps the terms that the fixpoint found as a lower bound and 1 as
 * the upper bound, and the interval stays consistent with the estimate of an engine with the default cap. The same
 * holds for the estimate conditioned on consistency.
 */
public class TestIncompleteLineageBounds {
    private static final double TOLERANCE = 1e-9;

    static ProbMatEngine engine(Instance inst, String cap) {
        String key = "probmat.lineageCap";
        String old = System.getProperty(key);
        try {
            if (cap == null) {
                System.clearProperty(key);
            } else {
                System.setProperty(key, cap);
            }
            return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                    AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
        } finally {
            if (old == null) {
                System.clearProperty(key);
            } else {
                System.setProperty(key, old);
            }
        }
    }

    static boolean incomplete(ProbMatEngine engine, Triple f) {
        try {
            engine.lineageDnf(f);
            return false;
        } catch (NotComputed e) {
            return true;
        }
    }

    @Test
    public void lineagesBeyondTheCapGetSoundBounds() {
        int bounded = 0;
        for (Instance inst : SmallDataset.instances()) {
            ProbMatEngine full = engine(inst, null);
            ProbMatEngine small = engine(inst, "1");
            Node bottom = ProbMatEngine.bottomNode(PlanSet.read(TestDatasetSafePlans.plans(inst.family())));
            for (Triple f : full.materialization()) {
                if (f.getSubject().equals(bottom) || !incomplete(small, f)) {
                    continue;
                }
                Estimate estimate = small.estimate(f);
                assertSound(estimate, full.estimate(f), inst + " " + f);
                if (!estimate.isExact() && estimate.upper() == 1.0) {
                    bounded++;
                }
            }
        }
        assertTrue(bounded > 0, "no incomplete lineage was bounded");
    }

    /**
     * Conditioning keeps the bounds sound. A cap small enough to cut the lineage of a fact can also cut the lineage of
     * bottom, and then the conflict components, and with them the conditional estimate, are not computed; the test
     * checks the facts for which the lineage of bottom stays complete.
     */
    @Test
    public void conditionalEstimatesOfIncompleteLineagesAreSound() {
        int bounded = 0;
        for (String cap : new String[] {"1", "2", "4"}) {
            for (Instance inst : SmallDataset.instances()) {
                ProbMatEngine full = engine(inst, null);
                if (!full.consistent()) {
                    continue;
                }
                ProbMatEngine small = engine(inst, cap);
                Node bottom = ProbMatEngine.bottomNode(PlanSet.read(TestDatasetSafePlans.plans(inst.family())));
                for (Triple f : full.materialization()) {
                    if (f.getSubject().equals(bottom) || !incomplete(small, f)) {
                        continue;
                    }
                    Optional<Estimate> c;
                    try {
                        c = small.conditionalEstimate(f);
                    } catch (NotComputed bottomIncomplete) {
                        continue;
                    }
                    Optional<Estimate> r = full.conditionalEstimate(f);
                    if (c.isPresent() && r.isPresent()) {
                        assertSound(c.get(), r.get(), inst + " " + f + " | cons, cap " + cap);
                        if (!c.get().isExact() && c.get().upper() == 1.0) {
                            bounded++;
                        }
                    }
                }
            }
        }
        assertTrue(bounded > 0, "no incomplete lineage was bounded under conditioning");
    }

    /** The two intervals overlap, and two exact values agree. */
    static void assertSound(Estimate estimate, Estimate reference, String where) {
        assertTrue(estimate.lower() <= reference.upper() + TOLERANCE, where);
        assertTrue(reference.lower() <= estimate.upper() + TOLERANCE, where);
        if (estimate.isExact() && reference.isExact()) {
            assertEquals(reference.value(), estimate.value(), TOLERANCE, where);
        }
    }
}
