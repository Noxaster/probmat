package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestPlannerBoundaries {
    @TempDir Path temp;
    private static final String NS = TestTBoxCompiler.NS;

    @Test public void hundredsOfSubclassesRetainTheSafeRoute() throws Exception {
        StringBuilder text = new StringBuilder(TestTBoxCompiler.PREFIXES);
        for (int i = 0; i < 400; i++) text.append(":B").append(i).append(" rdfs:subClassOf :A .\n");
        Path tbox = temp.resolve("tbox.ttl"); Files.writeString(tbox, text);
        Path out = temp.resolve("plans"); PlanGenerator.generate(tbox, out);
        var relation = PlanSet.read(out).relations().get("A");
        assertEquals(PlanSet.Kind.SAFE, relation.kind());
        assertEquals("L0", relation.level());
        assertEquals(401, relation.atoms().size());
    }

    @Test public void repeatedRunsProduceIdenticalBundles() throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, TestTBoxCompiler.PREFIXES
                + "[ owl:intersectionOf (:A [ owl:onProperty :R ; owl:someValuesFrom :B ]) ] rdfs:subClassOf :C . "
                + ":D rdfs:subClassOf :C . :A owl:disjointWith :B .");
        Path first = temp.resolve("first"), second = temp.resolve("second");
        PlanGenerator.generate(tbox, first); PlanGenerator.generate(tbox, second);
        try (var files = Files.list(first)) {
            for (Path file : files.toList()) assertEquals(Files.readString(file), Files.readString(second.resolve(file.getFileName())), file.toString());
        }
    }

    @Test public void constantsAndMixedAnnotationsKeepOneUnderlyingEvent() throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, TestTBoxCompiler.PREFIXES
                + "[ owl:onProperty :R ; owl:hasValue :fixed ] rdfs:subClassOf :A, owl:Nothing . :R rdfs:domain :B .");
        Path out = temp.resolve("plans"); PlanGenerator.generate(tbox, out);
        PlanSet plans = PlanSet.read(out);
        assertEquals(PlanSet.Kind.LINEAGE, plans.relations().get("A").kind());
        List<Rule> rules = Rule.parseRules(Files.readString(out.resolve("rules.jena")));
        for (boolean terms : List.of(false, true)) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            annotate(graph, edge("R", "fixed"), 0.3, terms);
            annotate(graph, edge("R", "fixed"), 0.3, !terms);
            annotate(graph, edge("R", "other"), 0.6, terms);
            var engine = new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB), rules);
            assertEquals(0.7, engine.consistency(), 1e-12);
            assertEquals(0.3, engine.probability(type("A")), 1e-12);
            assertEquals(0.72, engine.probability(type("B")), 1e-12);
            assertEquals(0.0, engine.conditionalProbability(type("A")).orElseThrow(), 1e-12);
            assertEquals(0.6, engine.conditionalProbability(type("B")).orElseThrow(), 1e-12);
            graph.close();
        }
    }

    @Test public void constantHeadsFeedClosureAndDownstreamRules() throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, TestTBoxCompiler.PREFIXES + ":A rdfs:subClassOf [ owl:onProperty :R ; owl:hasValue :fixed ] . "
                + ":R a owl:TransitiveProperty ; rdfs:domain :B .");
        Path out = temp.resolve("plans"); PlanGenerator.generate(tbox, out);
        var plans = PlanSet.read(out);
        assertEquals(PlanSet.Kind.CLOSURE, plans.relations().get("R").kind());
        var rules = Rule.parseRules(Files.readString(out.resolve("rules.jena")));
        for (boolean terms : List.of(false, true)) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            annotate(graph, type("A"), 0.5, terms);
            Triple next = Triple.create(NodeFactory.createURI(NS + "fixed"), NodeFactory.createURI(NS + "R"), NodeFactory.createURI(NS + "other"));
            annotate(graph, next, 0.4, terms);
            var engine = new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB), rules);
            assertEquals(0.2, engine.probability(edge("R", "other")), 1e-12);
            assertEquals(0.5, engine.probability(type("B")), 1e-12);
            graph.close();
        }
    }

    private static Triple edge(String p, String o) {
        return Triple.create(NodeFactory.createURI(NS + "a"), NodeFactory.createURI(NS + p), NodeFactory.createURI(NS + o));
    }
    private static Triple type(String c) {
        return Triple.create(NodeFactory.createURI(NS + "a"), RDF.type.asNode(), NodeFactory.createURI(NS + c));
    }
    private static void annotate(Graph graph, Triple fact, double p, boolean terms) {
        graph.add(fact);
        var subject = terms ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
        if (!terms) graph.add(Triple.create(subject, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
        graph.add(Triple.create(subject, AnnotatedGraph.PROB, NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }
}
