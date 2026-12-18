package org.probmat.plan;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.function.Consumer;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;

public class TestPlanRegressions {
    private static final String NS = "http://ex.org/o#";

    private static Node iri(String name) {
        return NodeFactory.createURI(NS + name);
    }

    private static Triple type(String cls) {
        return Triple.create(iri("a"), RDF.type.asNode(), iri(cls));
    }

    private static Triple edge(String property, Node object) {
        return Triple.create(iri("a"), iri(property), object);
    }

    private static void annotate(Graph graph, Triple fact, double p, boolean term) {
        if (p == 0) {
            return;
        }
        graph.add(fact);
        Node subject = term ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
        if (!term) {
            graph.add(Triple.create(subject, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
        }
        graph.add(Triple.create(subject, AnnotatedGraph.PROB,
                NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }

    private static void restore(String property, String value) {
        if (value == null) {
            System.clearProperty(property);
        } else {
            System.setProperty(property, value);
        }
    }

    private static void eachMode(String family, Graph graph, Consumer<ProbMatEngine> check) throws IOException {
        Path dir = Path.of("src/test/resources/probmat-plan-regressions", family);
        PlanSet plans = PlanSet.read(dir.resolve("plans"));
        List<Rule> rules = Rule.parseRules(Files.readString(dir.resolve("rules.jena")));
        String oldPlan = System.getProperty("probmat.planEval");
        String oldSafe = System.getProperty("probmat.safeDirect");
        try {
            for (String mode : List.of("sparql", "direct", "safe-direct")) {
                System.setProperty("probmat.planEval", mode.equals("direct") ? "direct" : "sparql");
                System.setProperty("probmat.safeDirect", Boolean.toString(mode.equals("safe-direct")));
                check.accept(new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB), rules));
            }
        } finally {
            restore("probmat.planEval", oldPlan);
            restore("probmat.safeDirect", oldSafe);
        }
    }

    private static void probability(ProbMatEngine engine, Triple fact, double raw, double conditional) {
        assertTrue(engine.graph().contains(fact));
        assertEquals(raw, engine.probability(fact), 1e-14);
        assertEquals(conditional, engine.conditionalProbability(fact).orElseThrow(), 1e-14);
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void fixedHeadsAndTheirDependentsRetainDerivedProofs(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("A"), 0.5, term);
        annotate(graph, edge("R", iri("fixed")), 0.2, term);
        eachMode("constant-head", graph, engine -> {
            probability(engine, edge("R", iri("fixed")), 0.6, 0.6);
            probability(engine, type("B"), 0.6, 0.6);
        });
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void fixedBodiesMatchOnlyTheSpecifiedObject(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, edge("R", iri("fixed")), 0.5, term);
        annotate(graph, edge("R", iri("other")), 0.4, term);
        eachMode("constant-body", graph, engine -> {
            probability(engine, type("A"), 0.5, 0.5);
            probability(engine, type("B"), 0.5, 0.5);
        });
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void aFixedConflictDoesNotKillEveryFactOfTheRelation(boolean term) throws IOException {
        for (double p : new double[] {0.0, 0.5, 1.0}) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            annotate(graph, edge("R", iri("fixed")), p, term);
            annotate(graph, edge("R", iri("other")), 0.4, term);
            eachMode("constant-bottom", graph, engine -> {
                assertEquals(1 - p, engine.consistency(), 1e-14);
                if (p == 1.0) {
                    assertTrue(engine.conditionalProbability(type("A")).isEmpty());
                } else {
                    probability(engine, type("A"), p + (1 - p) * 0.4, 0.4);
                    probability(engine, edge("R", iri("other")), 0.4, 0.4);
                    if (p > 0) {
                        probability(engine, edge("R", iri("fixed")), p, 0.0);
                    }
                }
            });
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void conditioningIncludesConflictsDerivedThroughFixedHeads(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("A"), 0.5, term);
        annotate(graph, type("D"), 0.2, term);
        eachMode("constant-chain-bottom", graph, engine -> {
            assertEquals(0.9, engine.consistency(), 1e-14);
            probability(engine, edge("R", iri("fixed")), 0.5, 4.0 / 9.0);
            probability(engine, type("B"), 0.5, 4.0 / 9.0);
        });
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void closureKeepsEdgesDerivedThroughFixedHeads(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("A"), 0.5, term);
        annotate(graph, Triple.create(iri("fixed"), iri("R"), iri("b")), 0.4, term);
        eachMode("constant-closure", graph, engine -> probability(engine, edge("R", iri("b")), 0.2, 0.2));
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void owlNothingMakesInstancesInconsistent(boolean term) throws IOException {
        for (double p : new double[] {0.5, 1.0}) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            annotate(graph, type("A"), p, term);
            eachMode("owl-nothing", graph, engine -> {
                assertEquals(1 - p, engine.consistency(), 1e-14);
                assertEquals(p, engine.probability(type("A")), 1e-14);
                if (p == 1.0) {
                    assertTrue(engine.conditionalProbability(type("A")).isEmpty());
                } else {
                    probability(engine, type("A"), p, 0.0);
                }
            });
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void anEmptyRangeMakesItsEdgesInconsistent(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, edge("R", iri("b")), 0.4, term);
        eachMode("owl-nothing-range", graph, engine -> {
            assertEquals(0.6, engine.consistency(), 1e-14);
            probability(engine, edge("R", iri("b")), 0.4, 0.0);
        });
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void anonymousDisjointClassesContributeToConditioning(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("A"), 0.5, term);
        annotate(graph, type("B"), 0.6, term);
        annotate(graph, type("C"), 0.7, term);
        eachMode("owl-disjoint-expression", graph, engine -> {
            assertEquals(0.79, engine.consistency(), 1e-14);
            probability(engine, type("C"), 0.7, 49.0 / 79.0);
        });
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void longPropertyChainsReachTheLineagePlan(boolean term) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < 10; i++) {
            annotate(graph, Triple.create(iri("v" + i), iri("p" + i), iri("v" + (i + 1))), 0.5, term);
        }
        eachMode("owl-chain10", graph, engine -> {
            assertEquals(1.0, engine.consistency());
            probability(engine, Triple.create(iri("v0"), iri("Q"), iri("v10")), 1.0 / 1024, 1.0 / 1024);
        });
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    public void projectionUsesTermIdentityForLiteralsAndResources(boolean term) throws IOException {
        Node integer = NodeFactory.createLiteralDT("1", XSDDatatype.XSDinteger);
        Node blank = NodeFactory.createBlankNode();
        List<Node[]> pairs = List.of(
                new Node[] {NodeFactory.createLiteralDT("01", XSDDatatype.XSDinteger), integer},
                new Node[] {NodeFactory.createLiteralDT("1", XSDDatatype.XSDint), integer},
                new Node[] {integer, integer},
                new Node[] {NodeFactory.createLiteralLang("one", "en"), NodeFactory.createLiteralLang("one", "de")},
                new Node[] {blank, blank}, new Node[] {blank, NodeFactory.createBlankNode()},
                new Node[] {iri("one"), iri("two")});
        for (Node[] pair : pairs) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            annotate(graph, edge("R", pair[0]), 0.5, term);
            annotate(graph, edge("S", pair[1]), 0.4, term);
            eachMode("projection", graph, engine -> probability(engine, edge("Q", pair[1]), 0.2, 0.2));
        }
    }
}
