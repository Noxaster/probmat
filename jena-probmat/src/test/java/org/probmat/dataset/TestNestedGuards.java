package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/**
 * Nested guards on the nesting family: SeniorResearcher (∃supervises.(∃authored.Paper)) has a nested guarded plan. Its
 * guard fails for a when two supervisees share an uncertain Paper fact (h0), and holds when they share only a
 * certain one (shared-certain) or nothing (tree). Where the guard holds, the nested plan gives the exact probability.
 */
public class TestNestedGuards {
    static final String EX = "http://ex.org/o#";

    static ProbMatEngine engine(Instance inst) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    static Triple senior(String a) {
        return Triple.create(NodeFactory.createURI(EX + a), RDF.type.asNode(), NodeFactory.createURI(EX + "SeniorResearcher"));
    }

    @Test
    public void nestingRelationsHaveNestedGuardedPlans() {
        PlanSet plans = PlanSet.read(TestDatasetSafePlans.plans("nesting"));
        for (String r : new String[] {"SeniorResearcher", "LabMember"}) {
            assertEquals(PlanSet.Kind.GUARDED, plans.relations().get(r).kind(), r);
            assertTrue(plans.guardPatterns(r).isEmpty(), r + " has no index patterns");
        }
        assertEquals(PlanSet.Kind.LINEAGE, plans.relations().get("operatesAt").kind());
    }

    @Test
    public void theGuardFailsOnlyForAnUncertainSharedFact() {
        assertFalse(engine(new Instance("nesting", "h0")).guardHolds(senior("a")), "h0 shares the uncertain Paper(y1)");
        assertTrue(engine(new Instance("nesting", "tree")).guardHolds(senior("a")), "tree shares nothing");
        assertTrue(engine(new Instance("nesting", "shared-certain")).guardHolds(senior("a")),
                "shared-certain shares only the certain Paper(y1)");
    }

    @Test
    public void whereTheGuardHoldsTheNestedPlanIsExact() {
        for (String name : new String[] {"tree", "shared-certain"}) {
            Instance inst = new Instance("nesting", name);
            ProbMatEngine e = engine(inst);
            Triple f = senior("a");
            assertTrue(e.guardHolds(f), name);
            double truth = inst.truth().facts().values().stream().filter(x -> x.triple().equals(f)).findFirst()
                    .orElseThrow().pr();
            assertEquals(truth, e.probability(f), 1e-9, name);
        }
    }
}
