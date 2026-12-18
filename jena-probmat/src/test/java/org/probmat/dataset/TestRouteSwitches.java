package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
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
 * The route switches change the route, never the value: with -Dprobmat.guards=off every fact of
 * a guarded relation takes the violators' path, with -Dprobmat.closureModule=off every closure pair comes from its
 * recorded path lineage, with -Dprobmat.reach=off every fact of a reach relation comes from its lineage, and with
 * -Dprobmat.conflictComponents=single the whole lineage of bottom is one component.
 * Under each switch Pr(f), Pr(f | cons) and Pr(cons) of every instance of the small dataset equal truth.json, and
 * the switch is seen to have taken effect where the instance exercises the module.
 */
public class TestRouteSwitches {
    static final double EPS = 1e-9;

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    static ProbMatEngine engine(Instance inst) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    /** Builds the engine under the property and checks every value; returns the number of facts the switch rerouted. */
    static int checkUnder(String property, String value, Instance inst) {
        java.util.Set<String> reachByDefault = property.equals("probmat.reach")
                ? engine(inst).reachRelations().keySet() : java.util.Set.of();
        String old = System.getProperty(property);
        System.setProperty(property, value);
        try {
            ProbMatEngine e = engine(inst);
            Truth truth = inst.truth();
            assertEquals(truth.prCons(), e.consistency(), EPS, inst + ": Pr(cons) under " + property + "=" + value);
            int rerouted = 0;
            for (Fact f : truth.facts().values()) {
                assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": Pr(" + f.triple() + ") under " + property + "=" + value);
                OptionalDouble c = e.conditionalProbability(f.triple());
                if (f.prCond() == null) {
                    assertTrue(c.isEmpty(), inst + ": Pr(" + f.triple() + " | cons) is undefined");
                } else {
                    assertEquals(f.prCond(), c.getAsDouble(), EPS, inst + ": Pr(" + f.triple() + " | cons) under " + property + "=" + value);
                }
                switch (property) {
                    case "probmat.guards" -> {
                        if (f.plan().equals("guarded")) {
                            assertFalse(e.guardHolds(f.triple()), inst + ": guard still evaluated for " + f.triple());
                            assertEquals("guarded_lineage", e.route(f.triple()));
                            rerouted++;
                        }
                    }
                    case "probmat.closureModule" -> {
                        if (f.plan().equals("closure")) {
                            assertTrue(e.closureReliability(f.triple()).isEmpty(), inst + ": closure module still used for " + f.triple());
                            assertEquals("closure_lineage", e.route(f.triple()));
                            rerouted++;
                        }
                    }
                    case "probmat.reach" -> {
                        assertTrue(e.reachRelations().isEmpty(), inst + ": reach route still on");
                        if (reachByDefault.contains(f.relation())) {
                            assertEquals("lineage", e.route(f.triple()), inst + ": route of " + f.triple());
                            rerouted++;
                        }
                    }
                    default -> { }
                }
            }
            if (property.equals("probmat.conflictComponents") && e.consistent()) {
                assertFalse(e.conflicts().split(), inst + ": components still split");
                assertTrue(e.conflicts().size() <= 1, inst + ": " + e.conflicts().size() + " components under the single switch");
                rerouted = e.conflicts().size();
            }
            assertEquals(value, e.switches().get(property.substring("probmat.".length())), "switch recorded in switches()");
            return rerouted;
        } finally {
            if (old == null) System.clearProperty(property); else System.setProperty(property, old);
        }
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void guardsOffKeepsValues(Instance inst) {
        checkUnder("probmat.guards", "off", inst);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void closureModuleOffKeepsValues(Instance inst) {
        checkUnder("probmat.closureModule", "off", inst);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void singleComponentKeepsValues(Instance inst) {
        checkUnder("probmat.conflictComponents", "single", inst);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void reachOffKeepsValues(Instance inst) {
        checkUnder("probmat.reach", "off", inst);
    }

    @Test
    public void switchesTakeEffectSomewhere() {
        int guarded = 0, closure = 0, merged = 0, reach = 0;
        for (Instance inst : SmallDataset.instances()) {
            guarded += checkUnder("probmat.guards", "off", inst);
            closure += checkUnder("probmat.closureModule", "off", inst);
            reach += checkUnder("probmat.reach", "off", inst);
            // an instance whose bottom has several components under the default must have one under the switch
            ProbMatEngine plain = engine(inst);
            if (plain.consistent() && plain.conflicts().size() > 1) {
                checkUnder("probmat.conflictComponents", "single", inst);
                merged++;
            }
        }
        assertTrue(guarded > 0, "no guarded fact was rerouted");
        assertTrue(closure > 0, "no closure pair was rerouted");
        assertTrue(merged > 0, "no instance has several conflict components to merge");
        assertTrue(reach > 0, "no membership left the reach route");
        System.out.println("rerouted: guarded facts " + guarded + ", closure pairs " + closure
                + ", instances with merged components " + merged + ", reach facts " + reach);
    }

    @Test
    public void defaultsAreUnchanged() {
        ProbMatEngine e = engine(SmallDataset.instances().get(0));
        assertEquals("on", e.switches().get("guards"));
        assertEquals("on", e.switches().get("closureModule"));
        assertEquals("on", e.switches().get("reach"));
        assertEquals("split", e.switches().get("conflictComponents"));
        assertEquals("plans", e.switches().get("execution"));
    }
}
