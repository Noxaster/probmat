package org.probmat.plan;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Path;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.dataset.SmallDataset;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;

public class TestConditioningAnnotations {
    private static final String EX = "http://ex.org/o#";
    private static final double EPS = 1e-12;

    private static Triple fact(String relation) {
        return Triple.create(NodeFactory.createURI(EX + "x"), RDF.type.asNode(), NodeFactory.createURI(EX + relation));
    }

    private static void annotate(Graph graph, String relation, double p, boolean tripleTerm) {
        if (p == 0) {
            return;
        }
        Triple fact = fact(relation);
        graph.add(fact);
        Node subject = tripleTerm ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
        if (!tripleTerm) {
            graph.add(Triple.create(subject, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
        }
        graph.add(Triple.create(subject, AnnotatedGraph.PROB,
                NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }

    private static PlanSet plans() {
        return PlanSet.read(Path.of("src/test/resources/probmat-small-plans/unsatisfiable"));
    }

    private static ProbMatEngine engine(boolean tripleTerm, double library, double closed) {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, "Library", library, tripleTerm);
        annotate(graph, "Stadium", 0.2, tripleTerm);
        annotate(graph, "Closed", closed, tripleTerm);
        AnnotatedGraph abox = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        int facts = abox.probabilities().size();
        assertEquals(tripleTerm ? 0 : facts, abox.annotationCounts().get(0).intValue());
        assertEquals(tripleTerm ? facts : 0, abox.annotationCounts().get(1).intValue());
        return new ProbMatEngine(plans(), abox, SmallDataset.rules("unsatisfiable"));
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void emptyTouchedGroupStillConditionsOnImpossibleProofs(boolean tripleTerm) {
        ProbMatEngine engine = engine(tripleTerm, 0.5, 0);
        PlanSet plans = plans();
        var touched = plans.relationOf(fact("Venue")).touchedGroups();
        assertFalse(touched.isEmpty());
        assertTrue(touched.stream().allMatch(g -> engine.bottomByGroup().get(g).isEmpty()));
        assertEquals(0.6, engine.probability(fact("Venue")), EPS);
        assertEquals(0.5, engine.consistency(), EPS);
        assertEquals(0.2, engine.conditionalProbability(fact("Venue")).orElseThrow(), EPS);
        assertEquals(0.0, engine.conditionalProbability(fact("Library")).orElseThrow(), EPS);
        assertTrue(plans.conditionOnLineage("Venue"));
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void activeTouchedGroupStillAccountsForBothConflicts(boolean tripleTerm) {
        ProbMatEngine engine = engine(tripleTerm, 0.5, 0.3);
        var touched = plans().relationOf(fact("Venue")).touchedGroups();
        assertTrue(touched.stream().anyMatch(g -> !engine.bottomByGroup().get(g).isEmpty()));
        assertEquals(0.6, engine.probability(fact("Venue")), EPS);
        assertEquals(0.47, engine.consistency(), EPS);
        assertEquals(7.0 / 47.0, engine.conditionalProbability(fact("Venue")).orElseThrow(), EPS);
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void absentConflictsLeaveTheProbabilityUnchanged(boolean tripleTerm) {
        ProbMatEngine engine = engine(tripleTerm, 0, 0);
        assertEquals(1.0, engine.consistency(), EPS);
        assertEquals(0.2, engine.probability(fact("Venue")), EPS);
        assertEquals(0.2, engine.conditionalProbability(fact("Venue")).orElseThrow(), EPS);
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void certainConflictLeavesConditioningUndefined(boolean tripleTerm) {
        ProbMatEngine engine = engine(tripleTerm, 1, 0);
        assertEquals(0.0, engine.consistency(), EPS);
        assertTrue(engine.conditionalProbability(fact("Venue")).isEmpty());
        assertTrue(engine.conditionalProbability(fact("Library")).isEmpty());
    }
}
