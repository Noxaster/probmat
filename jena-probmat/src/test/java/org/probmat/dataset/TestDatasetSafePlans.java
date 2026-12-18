package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Path;
import java.util.HashMap;
import java.util.Map;
import java.util.stream.Stream;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.plan.PlanSet.Kind;
import org.probmat.plan.SafePlans;

/** The generated SPARQL safe plans, run in ARQ, give the probability of every fact with plan=safe. */
public class TestDatasetSafePlans {
    static final double EPS = 1e-9;

    static Path plans(String family) {
        return SmallDataset.root().getParent().resolve("probmat-small-plans").resolve(family);
    }

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    /** Run every safe plan of the instance's family. */
    static Map<Triple, Double> safeProbabilities(Instance inst) {
        PlanSet ps = PlanSet.read(plans(inst.family()));
        AnnotatedGraph g = AnnotatedGraph.read(inst.abox().toString());
        Map<Triple, Double> out = new HashMap<>();
        for (PlanSet.Relation r : ps.relations().values()) {
            if (r.kind() == Kind.SAFE) {
                out.putAll(SafePlans.run(r, g.source()));
            }
        }
        return out;
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void safeFactsMatchTruth(Instance inst) {
        Truth truth = inst.truth();
        Map<Triple, Double> got = safeProbabilities(inst);
        for (Fact f : truth.facts().values()) {
            if (!f.plan().equals("safe")) {
                continue;
            }
            Double p = got.get(f.triple());
            assertNotNull(p, inst + ": no safe-plan answer for " + f.triple());
            assertEquals(f.pr(), p, EPS, inst + ": " + f.triple());
        }
        for (Map.Entry<Triple, Double> e : got.entrySet()) {
            Fact f = truth.facts().get(e.getKey());
            assertNotNull(f, inst + ": the safe plan answers " + e.getKey() + ", which is not in the materialization");
            assertEquals("safe", f.plan(), inst + ": " + e.getKey());
        }
    }

    @Test
    public void everySafeFactOfTheDatasetIsCovered() {
        int expected = 0;
        int matched = 0;
        for (Instance inst : SmallDataset.instances()) {
            Map<Triple, Double> got = safeProbabilities(inst);
            for (Fact f : inst.truth().facts().values()) {
                if (f.plan().equals("safe")) {
                    expected++;
                    Double p = got.get(f.triple());
                    if (p != null && Math.abs(p - f.pr()) <= EPS) {
                        matched++;
                    }
                }
            }
        }
        assertEquals(expected, matched);
        assertTrue(expected > 600, "the dataset has " + expected + " safe facts");
    }

    @Test
    public void selfLoopsAndCertainFacts() {
        String ex = SmallDataset.EX;
        Map<Triple, Double> loop = safeProbabilities(new Instance("safe", "self-loop"));
        assertEquals(0.684, loop.get(Triple.create(NodeFactory.createURI(ex + "t1"), RDF.type.asNode(),
                NodeFactory.createURI(ex + "WorkingStudent"))), EPS, "advises(t1,t1) alone derives WorkingStudent(t1)");
        assertEquals(0.79, loop.get(Triple.create(NodeFactory.createURI(ex + "e1"), RDF.type.asNode(),
                NodeFactory.createURI(ex + "Consultant"))), EPS, "mentors(e1,e1) and Expert(e1) are absorbed by Expert(e1)");
        Map<Triple, Double> certain = safeProbabilities(new Instance("safe", "certain-facts"));
        assertEquals(0.75, certain.get(Triple.create(NodeFactory.createURI(ex + "t1"), RDF.type.asNode(),
                NodeFactory.createURI(ex + "Teacher"))), EPS, "both courses of t1 are certain");
        assertEquals(1.0, certain.get(Triple.create(NodeFactory.createURI(ex + "s1"), RDF.type.asNode(),
                NodeFactory.createURI(ex + "Person"))), EPS, "a certain advises fact makes s1 a certain person");
    }
}
