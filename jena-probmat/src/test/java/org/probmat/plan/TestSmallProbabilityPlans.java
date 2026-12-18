package org.probmat.plan;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.nio.file.Path;
import java.util.List;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.RunningExample;
import org.probmat.dataset.SmallDataset;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;

public class TestSmallProbabilityPlans {
    private static void annotate(Graph graph, Triple triple, double p) {
        graph.add(triple);
        Node reifier = NodeFactory.createBlankNode();
        graph.add(Triple.create(reifier, RDF.reifies.asNode(), NodeFactory.createTripleTerm(triple)));
        graph.add(Triple.create(reifier, AnnotatedGraph.PROB,
                NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }

    @Test
    public void generatedSparqlAndDirectPlansAgreeAtProbabilityExtremes() {
        String previous = System.getProperty("probmat.planEval");
        try {
            PlanSet plans = PlanSet.read(Path.of("src/test/resources/probmat-small-plans/running"));
            for (double p : new double[] {1e-200, 1e-20, 0.5, Math.nextDown(1.0), 1.0}) {
                for (boolean two : List.of(false, true)) {
                    Graph graph = GraphMemFactory.createDefaultGraph();
                    annotate(graph, RunningExample.worksInDublin, p);
                    if (two) {
                        annotate(graph, RunningExample.worksInIreland, p);
                    }
                    double expected = two ? p + (1 - p) * p : p;
                    for (String mode : List.of("sparql", "direct")) {
                        System.setProperty("probmat.planEval", mode);
                        ProbMatEngine engine = new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                                SmallDataset.rules("running"));
                        assertEquals(expected, engine.probability(RunningExample.employedAlice), expected * 1e-13,
                                mode + ", probability " + p + ", two witnesses " + two);
                    }
                }
            }
        } finally {
            if (previous == null) {
                System.clearProperty("probmat.planEval");
            } else {
                System.setProperty("probmat.planEval", previous);
            }
        }
    }
}
