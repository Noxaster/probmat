package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestTBoxCompiler.PREFIXES;
import static org.probmat.planner.TestTBoxCompiler.NS;

import java.io.StringReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

import org.apache.jena.rdf.model.ModelFactory;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestOwl2BenchCompatibility {
    @TempDir Path temp;

    @Test
    public void inventoryKeepsBackgroundFactsAndInspectsEveryAxiom() {
        var model = ModelFactory.createDefaultModel();
        try {
            model.read(new StringReader(PREFIXES + """
                    :Student a owl:Class ; rdfs:subClassOf :Person ; owl:hasKey (:hasID) .
                    :Person a owl:Class .
                    :hasID a owl:DatatypeProperty, owl:FunctionalProperty .
                    :alice a owl:NamedIndividual, :Student ; :hasID "7" .
                    [] a owl:AllDifferent ; owl:distinctMembers (:alice :bob) .
                    """), null, "TTL");
            var original = ModelFactory.createDefaultModel().add(model);
            try {
                Map<String, Object> report = Owl2BenchCompatibility.inspect(model, NS);
                assertEquals("accepted", ((Map<?, ?>)report.get("full_compiler")).get("status"));
                assertEquals(3, ((List<?>)report.get("background_assertions")).size());
                assertTrue(((List<?>)report.get("unclassified_statements")).isEmpty());
                Map<?, ?> summary = (Map<?, ?>)report.get("axiom_summary");
                assertEquals(Map.of("accepted", 1), summary.get("http://www.w3.org/2002/07/owl#hasKey"));
                assertEquals(Map.of("accepted", 1), summary.get("http://www.w3.org/2000/01/rdf-schema#subClassOf"));
                assertTrue(model.isIsomorphicWith(original));
            } finally { original.close(); }
        } finally { model.close(); }
    }

    @Test
    public void unrecognizedStatementsAreReportedInsteadOfDropped() {
        var model = ModelFactory.createDefaultModel();
        try {
            model.read(new StringReader(PREFIXES + ":A :unrecognized :B ."), null, "TTL");
            var report = Owl2BenchCompatibility.inspect(model, NS);
            assertEquals(1, ((List<?>)report.get("unclassified_statements")).size());
        } finally { model.close(); }
    }

    @ParameterizedTest
    @ValueSource(strings = {
            ":hasHead a owl:FunctionalProperty .",
            ":isHeadOf a owl:InverseFunctionalProperty .",
            ":Student owl:hasKey (:hasID) .",
            "[] a owl:AllDifferent ; owl:distinctMembers (:alice :bob) .",
            ":LeisureStudent rdfs:subClassOf [ owl:onProperty :takesCourse ; owl:onClass :Course ; owl:maxQualifiedCardinality 1 ] .",
            "owl:Thing a owl:Class ."
    })
    public void compilerAcceptsTheIdentifiedOwl2BenchConstructs(String tbox) {
        assertTrue(TestTBoxCompiler.compile(tbox).fullLineage());
    }

    @ParameterizedTest
    @ValueSource(strings = {
            ":hasID a owl:DatatypeProperty .",
            ":hasPublicationDate rdfs:range rdfs:Literal .",
            ":hasAge a owl:DatatypeProperty, owl:FunctionalProperty ; rdfs:range <http://www.w3.org/2001/XMLSchema#integer> ."
    })
    public void datatypeTestsAloneDoNotNeedEquality(String tbox) {
        assertFalse(TestTBoxCompiler.compile(tbox).fullLineage());
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void generatedChainPlansGiveTheProbabilityOfTheChain(Annotation annotation) throws Exception {
        Path tbox = temp.resolve("tbox.ttl"), output = temp.resolve("plans");
        Files.writeString(tbox, PREFIXES + ":memberOf owl:propertyChainAxiom (:worksFor :partOf) .");
        PlanGenerator.generate(tbox, output);
        Graph graph = GraphMemFactory.createDefaultGraph();
        Triple works = triple("alice", "worksFor", "department");
        Triple part = triple("department", "partOf", "university");
        Triple result = triple("alice", "memberOf", "university");
        annotate(graph, works, 0.5, annotation);
        annotate(graph, part, 0.8, annotation);
        annotate(graph, result, 0.2, annotation);
        AnnotatedGraph abox = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        assertEquals(3, abox.probabilities().size());
        ProbMatEngine engine = new ProbMatEngine(PlanSet.read(output), abox,
                Rule.parseRules(Files.readString(output.resolve("rules.jena"))));
        assertTrue(engine.graph().contains(result));
        assertEquals(0.52, engine.probability(result), 1e-12);
        assertEquals(1.0, engine.consistency(), 1e-12);
    }

    enum Annotation { A, B, MIXED, DUPLICATE }

    static void annotate(Graph graph, Triple fact, double p, Annotation mode) {
        graph.add(fact);
        for (boolean direct : mode == Annotation.A ? List.of(false) : mode == Annotation.B ? List.of(true) : List.of(false, true)) {
            for (int i = 0; i < (mode == Annotation.DUPLICATE ? 2 : 1); i++) {
                Node subject = direct ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
                if (!direct) graph.add(Triple.create(subject, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
                graph.add(Triple.create(subject, AnnotatedGraph.PROB, NodeFactory.createLiteralByValue(p)));
            }
        }
    }

    static Triple triple(String subject, String property, String object) {
        return Triple.create(NodeFactory.createURI(NS + subject), NodeFactory.createURI(NS + property), NodeFactory.createURI(NS + object));
    }
}
