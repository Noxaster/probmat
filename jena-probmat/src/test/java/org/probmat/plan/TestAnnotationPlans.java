package org.probmat.plan;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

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

public class TestAnnotationPlans {
    private static void annotate(Graph graph, Node property, double p, boolean tripleTerm) {
        Triple fact = RunningExample.worksInDublin;
        graph.add(fact);
        Node subject = tripleTerm ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
        if (!tripleTerm) {
            graph.add(Triple.create(subject, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
        }
        graph.add(Triple.create(subject, property,
                NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }

    private static PlanSet plans() {
        return PlanSet.read(Path.of("src/test/resources/probmat-small-plans/running"));
    }

    @Test
    public void annotationRepresentationsAndDuplicatesGiveTheSameAnswer() {
        PlanSet plans = plans();
        PlanSet.Relation employed = plans.relationOf(RunningExample.employedAlice);
        for (boolean terms : List.of(false, true)) {
            for (int copies : List.of(1, 2, 3)) {
                Graph graph = GraphMemFactory.createDefaultGraph();
                for (int i = 0; i < copies; i++) {
                    annotate(graph, AnnotatedGraph.PROB, 0.5, terms);
                }
                int sourceSize = graph.size();
                AnnotatedGraph abox = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
                assertEquals(0.5, SafePlans.run(employed, graph).get(RunningExample.employedAlice), 1e-15);
                assertEquals(0.5, SafePlans.run(employed, abox).get(RunningExample.employedAlice), 1e-15);
                assertEquals(0.5, new ProbMatEngine(plans, abox, SmallDataset.rules("running"))
                        .probability(RunningExample.employedAlice), 1e-15);
                assertEquals(sourceSize, graph.size());
                assertEquals(3, abox.planGraph().size());
            }
        }
    }

    @Test
    public void mixedRepresentationsAndCustomAnnotationPropertiesAreNormalized() {
        Graph graph = GraphMemFactory.createDefaultGraph();
        Node property = NodeFactory.createURI("urn:custom:probability");
        annotate(graph, property, 0.5, false);
        annotate(graph, property, 0.5, true);
        AnnotatedGraph abox = AnnotatedGraph.of(graph, property);
        assertEquals(0.5, SafePlans.run(plans().relationOf(RunningExample.employedAlice), abox)
                .get(RunningExample.employedAlice), 1e-15);
        assertEquals(3, abox.planGraph().size());
    }

    @Test
    public void differentProbabilitiesForOneFactStillFailValidation() {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, AnnotatedGraph.PROB, 0.5, false);
        annotate(graph, AnnotatedGraph.PROB, 0.6, true);
        assertThrows(IllegalArgumentException.class, () -> SafePlans.run(
                plans().relationOf(RunningExample.employedAlice), graph));
    }
}
