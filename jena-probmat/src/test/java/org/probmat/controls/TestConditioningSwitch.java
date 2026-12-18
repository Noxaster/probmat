package org.probmat.controls;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.OptionalDouble;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.engine.ProbMatEngine;
import org.probmat.plan.PlanSet;

/** The conditioning switch: switched off, it reports Pr(f) where ProbMat reports Pr(f | cons). */
public class TestConditioningSwitch {
    static final double EPS = 1e-9;

    @Test
    public void runningExample() {
        Instance inst = new Instance("running", "paper");
        PlanSet plans = TestNoisyOr.plans(inst);
        ProbMatEngine e = TestNoisyOr.engine(inst, plans);
        Triple employed = TestNoisyOr.unary("Employed", "alice");
        assertEquals(423.0 / 533.0, Conditioning.ON.probability(e, employed).getAsDouble(), EPS);
        assertEquals(0.846, Conditioning.OFF.probability(e, employed).getAsDouble(), EPS);
    }

    @Test
    public void unconditionedIsDefinedWhereConsistencyHasProbabilityZero() {
        Instance inst = new Instance("conditioning", "pr-cons-zero");
        PlanSet plans = TestNoisyOr.plans(inst);
        ProbMatEngine e = TestNoisyOr.engine(inst, plans);
        Truth truth = inst.truth();
        for (Fact f : truth.facts().values()) {
            OptionalDouble off = Conditioning.OFF.probability(e, f.triple());
            assertEquals(f.pr(), off.getAsDouble(), EPS, f.triple().toString());
            assertTrue(Conditioning.ON.probability(e, f.triple()).isEmpty(), f.triple().toString());
        }
    }

    @Test
    public void onUnlessSwitchedOff() {
        String old = System.getProperty("probmat.conditioning");
        try {
            System.clearProperty("probmat.conditioning");
            assertEquals(Conditioning.ON, Conditioning.fromSystemProperty());
            System.setProperty("probmat.conditioning", "off");
            assertEquals(Conditioning.OFF, Conditioning.fromSystemProperty());
        } finally {
            if (old == null) {
                System.clearProperty("probmat.conditioning");
            } else {
                System.setProperty("probmat.conditioning", old);
            }
        }
    }
}
