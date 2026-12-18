package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;

import java.nio.file.Files;
import java.nio.file.Path;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.api.parallel.ResourceLock;
import org.junit.jupiter.api.parallel.Resources;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;
import org.probmat.prob.NotComputed;

@ResourceLock(Resources.SYSTEM_PROPERTIES)
public class TestReplayLimit {
    @TempDir Path temp;

    private static Node uri(String name) {
        return NodeFactory.createURI("http://example.org/o#" + name);
    }

    private static void annotate(Graph graph, Triple fact, boolean direct) {
        graph.add(fact);
        Node term = NodeFactory.createTripleTerm(fact);
        Node ref = direct ? term : NodeFactory.createBlankNode();
        if (!direct) graph.add(Triple.create(ref, RDF.reifies.asNode(), term));
        graph.add(Triple.create(ref, AnnotatedGraph.PROB, NodeFactory.createLiteralDT("0.5", XSDDatatype.XSDdouble)));
    }

    private static void restore(String key, String value) {
        if (value == null) System.clearProperty(key);
        else System.setProperty(key, value);
    }

    @Test
    void onlyRecordedProofFailuresAreReusable() {
        var proof = NotComputed.recordedProofLimit(2);
        assertFalse(proof.isRecordedProofLimit(3));
        assertFalse(new NotComputed(proof.getMessage()).isRecordedProofLimit(2));
        assertFalse(new NotComputed("Requested proof limit exceeds 2").isRecordedProofLimit(2));
        assertFalse(new NotComputed("target deadline").isRecordedProofLimit(2));
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void replayLimitAppliesOnlyToTheSameEngineAndBudget(boolean direct) throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Path directory = temp.resolve("bundle");
        Files.writeString(tbox, """
                @prefix : <http://example.org/o#> .
                @prefix owl: <http://www.w3.org/2002/07/owl#> .
                @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
                :Student rdfs:subClassOf :Person .
                :name a owl:DatatypeProperty ; rdfs:range rdfs:Literal .
                :researchInterest a owl:DatatypeProperty ; rdfs:range rdfs:Literal .
                """);
        PlanGenerator.generate(tbox, directory);
        var rules = Rule.parseRules(Files.readString(directory.resolve("rules.jena")));
        var plans = PlanSet.read(directory);
        Graph graph = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < 5; i++)
            annotate(graph, Triple.create(uri("s"+i), RDF.type.asNode(), uri("Student")), direct);
        Triple name = Triple.create(uri("s0"), uri("name"), NodeFactory.createLiteralString("A"));
        Triple interest = Triple.create(uri("s0"), uri("researchInterest"), NodeFactory.createLiteralString("T"));
        annotate(graph, name, direct);
        annotate(graph, interest, direct);
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        String mode = System.getProperty("probmat.execution");
        String limit = System.getProperty("probmat.recordMaxProofs");
        try {
            System.setProperty("probmat.execution", "lineage");
            System.setProperty("probmat.recordMaxProofs", "1");
            var engine = new ProbMatEngine(plans, input, rules);
            var first = assertThrows(NotComputed.class, () -> engine.probability(name));
            assertEquals("Recorded OWL proof limit exceeds 1", first.getMessage());
            assertSame(first, assertThrows(NotComputed.class, () -> engine.probability(interest)));
            assertSame(first, assertThrows(NotComputed.class, () -> engine.probability(name)));
            assertEquals(0.5, engine.probability(Triple.create(uri("s0"), RDF.type.asNode(), uri("Person"))));
            var other = new ProbMatEngine(plans, input, rules);
            assertNotSame(first, assertThrows(NotComputed.class, () -> other.probability(name)));
            System.setProperty("probmat.recordMaxProofs", "2");
            assertEquals("Recorded OWL proof limit exceeds 2",
                    assertThrows(NotComputed.class, () -> engine.probability(name)).getMessage());
            System.setProperty("probmat.recordMaxProofs", "1000");
            assertEquals(0.5, engine.probability(name));
            assertEquals(0.5, engine.probability(interest));
        } finally {
            restore("probmat.execution", mode);
            restore("probmat.recordMaxProofs", limit);
        }
    }
}
