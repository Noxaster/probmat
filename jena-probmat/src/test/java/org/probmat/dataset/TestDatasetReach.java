package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.OptionalDouble;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.NodeFactory;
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
 * Acceptance of the reach route on the small dataset: in the reach family, where memberOf is reached by one stated
 * type edge and then the transitive relation up, every fact has the probability and the conditional probability of
 * truth.json, which the oracle computes by enumerating all worlds; the memberships take the reach route except those
 * whose type edges share an asserted triple with a subclass edge (punnedType), which take their lineage. No relation of
 * the other families has the form, so the route leaves their values as they were.
 */
public class TestDatasetReach {
    static final double EPS = 1e-9;
    static final String MEMBER_OF = SmallDataset.EX + "memberOf";
    static final String PUNNED = SmallDataset.EX + "punnedType";

    static Stream<Instance> reachInstances() {
        return SmallDataset.instances("reach");
    }

    static ProbMatEngine engine(Instance inst) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    record Counts(int facts, int memberships, int reach, int lineage) {}

    /** Whether the subject of a membership has a punnedType fact, which makes its events dependent. */
    static boolean punned(Instance inst, Fact f) {
        return inst.truth().aboxIds().values().stream().anyMatch(t -> t.getPredicate().getURI().equals(PUNNED)
                && t.getSubject().equals(f.triple().getSubject()));
    }

    static Counts check(Instance inst) {
        ProbMatEngine e = engine(inst);
        assertEquals(Set.of("memberOf"), e.reachRelations().keySet(), inst + ": memberOf is the reach relation");
        Truth truth = inst.truth();
        int facts = 0;
        int memberships = 0;
        int reach = 0;
        int lineage = 0;
        for (Fact f : truth.facts().values()) {
            assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": Pr(" + f.triple() + ")");
            OptionalDouble c = e.conditionalProbability(f.triple());
            assertEquals(f.prCond(), c.getAsDouble(), EPS, inst + ": Pr(" + f.triple() + " | cons)");
            assertTrue(e.estimate(f.triple()).isExact(), inst + ": estimate of " + f.triple());
            assertEquals(f.pr(), e.estimate(f.triple()).value(), EPS, inst + ": estimate of " + f.triple());
            facts++;
            if (!f.triple().getPredicate().equals(NodeFactory.createURI(MEMBER_OF))) {
                continue;
            }
            memberships++;
            String route = e.route(f.triple());
            if (punned(inst, f) && !e.certainFact(f.triple())) {
                assertEquals("lineage", route, inst + ": the events of " + f.triple() + " are dependent");
            } else {
                assertEquals("reach", route, inst + ": route of " + f.triple());
            }
            if (route.equals("reach")) {
                reach++;
            } else {
                lineage++;
            }
        }
        return new Counts(facts, memberships, reach, lineage);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("reachInstances")
    public void reachFactsMatchTruth(Instance inst) {
        check(inst);
    }

    @Test
    public void coverage() {
        int facts = 0;
        int memberships = 0;
        int reach = 0;
        int lineage = 0;
        for (Instance inst : reachInstances().toList()) {
            Counts c = check(inst);
            facts += c.facts();
            memberships += c.memberships();
            reach += c.reach();
            lineage += c.lineage();
        }
        System.out.println("reach family: " + facts + " facts, " + memberships + " memberships, " + reach
                + " by the reach route, " + lineage + " by their lineage");
        assertTrue(reach > 0 && lineage > 0, reach + " by the reach route, " + lineage + " by their lineage");
        assertEquals(memberships, reach + lineage);
    }

    @Test
    public void noOtherFamilyHasAReachRelation() {
        int instances = 0;
        for (Instance inst : SmallDataset.instances()) {
            if (inst.family().equals("reach")) {
                continue;
            }
            assertTrue(engine(inst).reachRelations().isEmpty(), inst + " has no reach relation");
            instances++;
        }
        assertTrue(instances > 50, instances + " instances of the other families");
    }
}
