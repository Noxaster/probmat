package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.OptionalDouble;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.LineageRecorder;
import org.probmat.plan.PlanSet;
import org.probmat.prob.NotComputed;

/**
 * The class hierarchy module changes no value on the small dataset: with and without it
 * (-Dprobmat.classHierarchy=false), every instance has the same materialization, the same recorded triples and
 * derivations in the same order, and every fact the same Pr and Pr(. | cons), bit for bit.
 */
public class TestDatasetClassHierarchy {

    static ProbMatEngine engine(SmallDataset.Instance inst, boolean module) {
        String before = System.getProperty("probmat.classHierarchy");
        if (!module) {
            System.setProperty("probmat.classHierarchy", "false");
        }
        // The bottom rules stay in RETE on both sides, so that the logs have the same order (TestGroundHeadRules).
        String groundHeads = System.getProperty("probmat.groundHeads");
        System.setProperty("probmat.groundHeads", "rete");
        try {
            return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                    AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
        } finally {
            if (groundHeads == null) {
                System.clearProperty("probmat.groundHeads");
            } else {
                System.setProperty("probmat.groundHeads", groundHeads);
            }
            if (before == null) {
                System.clearProperty("probmat.classHierarchy");
            } else {
                System.setProperty("probmat.classHierarchy", before);
            }
        }
    }

    static List<String> recording(LineageRecorder rec) {
        List<String> out = new ArrayList<>();
        for (int i = 0; i < rec.dictionary().size(); i++) {
            StringBuilder sb = new StringBuilder(rec.dictionary().triple(i).toString());
            for (int k = 0; k < rec.log().derivationCount(i); k++) {
                int pos = rec.log().derivation(i, k);
                sb.append(" | ").append(pos).append(' ').append(rec.rule(rec.log().ruleAt(pos)).getName());
                for (int b = 0; b < rec.log().bodyLengthAt(pos); b++) {
                    sb.append(' ').append(rec.log().bodyAt(pos, b));
                }
            }
            out.add(sb.toString());
        }
        return out;
    }

    static String value(ProbMatEngine e, Triple f, boolean conditioned) {
        try {
            if (!conditioned) {
                return Long.toHexString(Double.doubleToRawLongBits(e.probability(f)));
            }
            OptionalDouble c = e.conditionalProbability(f);
            return c.isPresent() ? Long.toHexString(Double.doubleToRawLongBits(c.getAsDouble())) : "undefined";
        } catch (NotComputed nc) {
            return "not computed";
        }
    }

    @Test
    public void everyValueIsTheSameWithAndWithoutTheModule() {
        int instances = 0;
        int withView = 0;
        long facts = 0;
        for (SmallDataset.Instance inst : SmallDataset.instances()) {
            ProbMatEngine off = engine(inst, false);
            ProbMatEngine on = engine(inst, true);
            assertEquals(new HashSet<>(off.materialization()), new HashSet<>(on.materialization()), inst.toString());
            assertEquals(recording(off.recorder()), recording(on.recorder()), inst + ": recording");
            boolean conditioned = off.consistent() && off.consistency() < 1.0;
            assertEquals(Double.doubleToRawLongBits(off.consistency()), Double.doubleToRawLongBits(on.consistency()));
            PlanSet plans = PlanSet.read(TestDatasetSafePlans.plans(inst.family()));
            for (Triple f : off.materialization()) {
                if (f.equals(SmallDataset.BOTTOM) || plans.relationOf(f) == null) {
                    continue;
                }
                assertEquals(value(off, f, false), value(on, f, false), inst + ": Pr " + f);
                if (conditioned) {
                    assertEquals(value(off, f, true), value(on, f, true), inst + ": Pr(. | cons) " + f);
                }
                facts++;
            }
            instances++;
            if (on.closureProfile().getOrDefault("class_rules_left_out", 0.0) > 0) {
                withView++;
            }
        }
        assertTrue(instances >= 55, "instances: " + instances);
        assertTrue(withView >= 5, "instances where the module leaves class rules out: " + withView);
        System.out.println("class hierarchy module: " + instances + " instances, " + withView
                + " with class rules left out, " + facts + " facts compared");
        assertTrue(facts > 1000, "facts compared: " + facts);
    }
}
