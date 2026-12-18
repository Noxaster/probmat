package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.HashSet;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.riot.RDFDataMgr;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/**
 * The materialization of the engine, with the closure pairs that the closure module keeps out of RETE, equals
 * materialization.nt of the dataset triple for triple, and the graph view answers find, contains and size as a set.
 */
public class TestDatasetMaterialization {

    static Stream<SmallDataset.Instance> all() {
        return SmallDataset.instances().stream();
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void materializationMatchesTheDataset(SmallDataset.Instance inst) {
        Set<Triple> want = new HashSet<>(RDFDataMgr.loadGraph(inst.dir().resolve("materialization.nt").toString())
                .find().toList());
        ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
        Graph g = e.graph();
        Set<Triple> got = new HashSet<>(g.find(Node.ANY, Node.ANY, Node.ANY).toList());
        assertEquals(want, got, inst.toString());
        assertEquals(want.size(), g.size(), inst + ": size");
        for (Triple t : want) {
            assertTrue(g.contains(t), inst + ": contains " + t);
            assertTrue(g.find(t.getSubject(), t.getPredicate(), Node.ANY).toList().contains(t), inst + ": find " + t);
        }
        assertEquals(want, e.materialization(), inst + ": materialization()");
    }
}
