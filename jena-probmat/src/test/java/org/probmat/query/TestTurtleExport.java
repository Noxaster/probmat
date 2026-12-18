package org.probmat.query;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.query.TestMaterializedQuery.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.cdt.CDTValue;
import org.apache.jena.cdt.CompositeDatatypeList;
import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.io.MaterializedTurtle;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;

public class TestTurtleExport {
    @TempDir Path temporary;

    static Node pm(String name) { return NodeFactory.createURI(MaterializedTurtle.NS + name); }
    static Stream<Instance> families() { return TestQuerySnapshot.families(); }

    private static Node object(Graph graph, Node subject, Node predicate) {
        var found = graph.find(subject, predicate, Node.ANY).toList();
        assertEquals(1, found.size(), subject + " " + predicate);
        return found.get(0).getObject();
    }

    private static double probability(Graph graph, Node subject, String property) {
        return Double.parseDouble(object(graph, subject, pm(property)).getLiteralLexicalForm());
    }

    private static boolean asserted(Graph graph, Node fact) {
        return Boolean.parseBoolean(object(graph, fact, pm("asserted")).getLiteralLexicalForm());
    }

    /** Every fact with its one identifier; "InputEvent" keeps only the asserted facts. */
    private static Map<Triple, Node> described(Graph graph, String type) {
        Map<Triple, Node> result = new HashMap<>();
        for (Triple declaration : graph.find(Node.ANY, RDF.type.asNode(), pm("MaterializedFact")).toList()) {
            Node node = declaration.getSubject();
            Triple fact = object(graph, node, RDF.reifies.asNode()).getTriple();
            assertTrue(node.isBlank());
            assertEquals(asserted(graph, node), graph.contains(node, pm("prob"), Node.ANY));
            if (type.equals("InputEvent") && !asserted(graph, node)) continue;
            assertNull(result.put(fact, node), "Each fact has one canonical identifier");
        }
        return result;
    }

    private static Set<Set<Node>> proofs(Graph graph, Node fact) {
        Set<Set<Node>> result = new HashSet<>();
        Node list = object(graph, fact, pm("proof"));
        assertEquals(MaterializedTurtle.LIST, list.getLiteralDatatypeURI());
        for (CDTValue proof : CompositeDatatypeList.getValue(list.getLiteral())) {
            Set<Node> events = new HashSet<>();
            for (CDTValue element : CompositeDatatypeList.getValue(proof.asNode().getLiteral())) {
                Node event = element.asNode();
                assertTrue(asserted(graph, event));
                assertTrue(events.add(event), "One asserted fact must not be repeated in a conjunction");
            }
            assertTrue(result.add(events), "One proof must not be repeated");
        }
        return result;
    }

    @ParameterizedTest(name = "Turtle proof lists across routes and annotation forms: {0}")
    @MethodSource("families")
    void listsAndProbabilitiesMatchTheOracle(Instance instance) throws Exception {
        for (int format = 0; format < 4; format++) {
            Graph source = GraphMemFactory.createDefaultGraph();
            int index = 0;
            for (var event : instance.truth().aboxProb().entrySet()) {
                annotate(source, event.getKey(), event.getValue(), format == 1 || format == 2 && index++ % 2 == 0);
                if (format == 3) {
                    annotate(source, event.getKey(), event.getValue(), true);
                    annotate(source, event.getKey(), event.getValue(), false);
                }
            }
            var input = AnnotatedGraph.of(source, AnnotatedGraph.PROB);
            var plans = PlanSet.read(plans(instance));
            var engine = new ProbMatEngine(plans, input, SmallDataset.rules(instance.family()));
            Path file = temporary.resolve("result-" + format + ".ttl");
            var summary = MaterializedTurtle.write(plans, input, engine, file);
            Graph exported = RDFDataMgr.loadGraph(file.toUri().toString());
            try {
                Map<Triple, Node> facts = described(exported, "MaterializedFact");
                Map<Triple, Node> events = described(exported, "InputEvent");
                assertEquals(engine.materialization(), facts.keySet());
                assertEquals(input.probabilities().keySet(), events.keySet());
                assertEquals(engine.graph().size(), summary.facts());
                assertEquals(events.size(), summary.asserted());
                String text = Files.readString(file);
                assertEquals(events.size(), text.lines().filter(l -> l.matches("_:asserted_[0-9]+ a pm:MaterializedFact ;")).count());
                assertEquals(facts.size() - events.size(),
                        text.lines().filter(l -> l.matches("_:derived_[0-9]+ a pm:MaterializedFact ;")).count());
                String shape = "\\[(_:asserted_[0-9]+(,_:asserted_[0-9]+)*)?\\]";
                assertEquals(List.of(), text.lines().filter(l -> l.startsWith("    pm:proof ")).filter(l -> !l.matches(
                        "    pm:proof \"\\[(" + shape + "(," + shape + ")*)?\\]\"\\^\\^cdt:List \\.")).toList());
                Node header = exported.find(Node.ANY, RDF.type.asNode(), pm("Materialization")).next().getSubject();
                assertEquals(engine.consistency(), probability(exported, header, "consistencyProb"), EPS);
                for (var event : events.entrySet()) assertEquals(input.probability(event.getKey()),
                        probability(exported, event.getValue(), "prob"), EPS);
                for (var entry : facts.entrySet()) {
                    assertTrue(exported.contains(entry.getKey()));
                    assertEquals(input.isAsserted(entry.getKey()),
                            Boolean.parseBoolean(object(exported, entry.getValue(), pm("asserted")).getLiteralLexicalForm()));
                }
                for (var truth : instance.truth().facts().values()) {
                    Node fact = facts.get(truth.triple());
                    assertEquals(truth.pr(), probability(exported, fact, "marginalProb"), EPS);
                    if (truth.prCond() == null) assertFalse(exported.contains(fact, pm("conditionalProb"), Node.ANY));
                    else assertEquals(truth.prCond(), probability(exported, fact, "conditionalProb"), EPS);
                    Set<Set<Node>> expected = new HashSet<>();
                    for (Set<String> proof : truth.lineage()) {
                        Set<Node> uncertain = new HashSet<>();
                        for (String id : proof) {
                            Triple event = instance.truth().aboxIds().get(id);
                            if (!input.isCertain(event)) uncertain.add(events.get(event));
                        }
                        expected.add(uncertain);
                    }
                    Set<Set<Node>> actual = new HashSet<>();
                    for (Set<Node> proof : proofs(exported, fact)) {
                        Set<Node> uncertain = new HashSet<>(proof);
                        uncertain.removeIf(event -> probability(exported, event, "prob") == 1.0);
                        actual.add(uncertain);
                    }
                    expected.removeIf(a -> expected.stream().anyMatch(b -> b.size() < a.size() && a.containsAll(b)));
                    actual.removeIf(a -> actual.stream().anyMatch(b -> b.size() < a.size() && a.containsAll(b)));
                    assertEquals(expected, actual, instance + " " + truth.triple());
                }
            } finally { exported.close(); }
        }
    }

    private PlanSet generate(String body) throws Exception {
        Path tbox = temporary.resolve("tbox.ttl");
        Files.writeString(tbox, "@prefix : <http://ex.org/o#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . "
                + "@prefix owl: <http://www.w3.org/2002/07/owl#> . " + body);
        Path directory = temporary.resolve("plans");
        PlanGenerator.generate(tbox, directory);
        return PlanSet.read(directory);
    }

    private ProbMatEngine engine(PlanSet plans, AnnotatedGraph input) throws Exception {
        return new ProbMatEngine(plans, input, Rule.parseRules(Files.readString(temporary.resolve("plans/rules.jena"))));
    }

    @Test
    void assertedFactWithAnotherProofKeepsItsInputProbabilityAndSharedEvent() throws Exception {
        PlanSet plans = generate(":Student rdfs:subClassOf :Person .");
        Graph source = GraphMemFactory.createDefaultGraph();
        Triple student = type("alice", "Student"), person = type("alice", "Person");
        annotate(source, student, .5, true);
        annotate(source, person, .4, false);
        AnnotatedGraph input = AnnotatedGraph.of(source, AnnotatedGraph.PROB);
        Path output = temporary.resolve("materialized.ttl");
        MaterializedTurtle.write(plans, input, engine(plans, input), output);
        Graph graph = RDFDataMgr.loadGraph(output.toUri().toString());
        var events = described(graph, "InputEvent");
        var facts = described(graph, "MaterializedFact");
        assertEquals(.4, probability(graph, events.get(person), "prob"), EPS);
        assertEquals(.7, probability(graph, facts.get(person), "marginalProb"), EPS);
        assertEquals(Set.of(Set.of(events.get(student)), Set.of(events.get(person))), proofs(graph, facts.get(person)));
        assertEquals(Set.of(Set.of(events.get(student))), proofs(graph, facts.get(student)));
        Set<Set<Node>> joint = new HashSet<>();
        for (Set<Node> a : proofs(graph, facts.get(person))) for (Set<Node> b : proofs(graph, facts.get(student))) {
            Set<Node> term = new HashSet<>(a);
            term.addAll(b);
            joint.add(term);
        }
        double jointProbability = 0;
        List<Node> variables = new ArrayList<>(events.values());
        for (int world = 0; world < 1 << variables.size(); world++) {
            Set<Node> present = new HashSet<>();
            double weight = 1;
            for (int i = 0; i < variables.size(); i++) {
                boolean exists = (world & 1 << i) != 0;
                double p = probability(graph, variables.get(i), "prob");
                weight *= exists ? p : 1 - p;
                if (exists) present.add(variables.get(i));
            }
            if (joint.stream().anyMatch(present::containsAll)) jointProbability += weight;
        }
        assertEquals(.5, jointProbability, EPS);
        graph.close();
    }

    @Test
    void turtlePreservesBlankNodesAndLiteralsWithoutInputAnnotations() throws Exception {
        PlanSet plans = generate(":p a owl:ObjectProperty .");
        Graph source = GraphMemFactory.createDefaultGraph();
        Node subject = NodeFactory.createBlankNode("p1");
        List<Node> objects = List.of(NodeFactory.createBlankNode("f1"), iri("object"),
                NodeFactory.createLiteralString("text\nwith \"quotes\""), NodeFactory.createLiteralLang("Bonjour", "fr"),
                NodeFactory.createLiteralDT("01", XSDDatatype.XSDinteger), NodeFactory.createLiteralDT("1", XSDDatatype.XSDinteger),
                NodeFactory.createLiteralDirLang("hello", "en", "ltr"));
        for (Node object : objects) {
            Triple fact = Triple.create(subject, iri("p"), object);
            annotate(source, fact, .5, true);
            source.add(Triple.create(NodeFactory.createTripleTerm(fact), iri("label"), NodeFactory.createLiteralString("original metadata")));
        }
        var input = AnnotatedGraph.of(source, AnnotatedGraph.PROB);
        Path output = temporary.resolve("terms.ttl");
        MaterializedTurtle.write(plans, input, engine(plans, input), output);
        Graph graph = RDFDataMgr.loadGraph(output.toUri().toString());
        var facts = described(graph, "MaterializedFact");
        var events = described(graph, "InputEvent");
        assertEquals(objects.size(), events.size());
        assertEquals(objects.size(), facts.size());
        Set<Node> subjects = new HashSet<>();
        for (var entry : events.entrySet()) {
            Triple fact = entry.getKey();
            subjects.add(fact.getSubject());
            assertTrue(graph.contains(fact));
            assertEquals(Set.of(Set.of(entry.getValue())), proofs(graph, facts.get(fact)));
            assertSame(entry.getValue(), facts.get(fact));
            assertEquals(Set.of(entry.getValue()), graph.find(Node.ANY, RDF.reifies.asNode(),
                    NodeFactory.createTripleTerm(fact)).mapWith(Triple::getSubject).toSet());
        }
        assertFalse(graph.contains(Node.ANY, iri("label"), Node.ANY));
        assertEquals(objects.size(), graph.find(Node.ANY, pm("prob"), Node.ANY).toList().size());
        assertEquals(1, subjects.size());
        assertEquals(2, graph.find(Node.ANY, iri("p"), Node.ANY).toList().stream()
                .filter(t -> t.getObject().isLiteral() && XSDDatatype.XSDinteger.getURI().equals(t.getObject().getLiteralDatatypeURI())).count());
        graph.close();
    }

    @Test
    void certainEqualityConsequencesUseTrueProofsAndRetainUncertainSources() throws Exception {
        PlanSet plans = generate(":p a owl:ObjectProperty .");
        Graph graph = GraphMemFactory.createDefaultGraph();
        Triple original = Triple.create(iri("alice"), iri("p"), iri("object"));
        Triple equality = Triple.create(iri("alice"), NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs"), iri("bob"));
        annotate(graph, original, .5, true);
        annotate(graph, equality, 1, false);
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        var engine = engine(plans, input);
        Path output = temporary.resolve("equality.ttl");
        MaterializedTurtle.write(plans, input, engine, output);
        Graph exported = RDFDataMgr.loadGraph(output.toUri().toString());
        var facts = described(exported, "MaterializedFact");
        var events = described(exported, "InputEvent");
        assertEquals(engine.materialization(), facts.keySet());
        Node derived = facts.get(Triple.create(iri("bob"), iri("p"), iri("object")));
        assertNotNull(derived);
        assertEquals(.5, probability(exported, derived, "marginalProb"), EPS);
        assertEquals(Set.of(Set.of(events.get(original))), proofs(exported, derived));
        assertEquals(Set.of(Set.of()), proofs(exported, facts.get(equality)));
        exported.close();
    }

    @Test
    void certainContradictionLeavesConditionalProbabilitiesUndefined() throws Exception {
        PlanSet plans = generate(":Student owl:disjointWith :Retired .");
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("alice", "Student"), 1, false);
        annotate(graph, type("alice", "Retired"), 1, true);
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        Path output = temporary.resolve("inconsistent.ttl");
        MaterializedTurtle.write(plans, input, engine(plans, input), output);
        Graph exported = RDFDataMgr.loadGraph(output.toUri().toString());
        Node header = exported.find(Node.ANY, RDF.type.asNode(), pm("Materialization")).next().getSubject();
        assertEquals("false", object(exported, header, pm("conditioningDefined")).getLiteralLexicalForm());
        assertEquals(0, probability(exported, header, "consistencyProb"), EPS);
        assertFalse(exported.contains(header, pm("formatVersion"), Node.ANY));
        assertFalse(exported.contains(Node.ANY, pm("conditionalProb"), Node.ANY));
        Triple bottom = object(exported, header, pm("contradiction")).getTriple();
        Node bottomFact = described(exported, "MaterializedFact").get(bottom);
        assertNotNull(bottomFact);
        assertEquals(1, probability(exported, bottomFact, "marginalProb"), EPS);
        assertFalse(proofs(exported, bottomFact).isEmpty());
        exported.close();
    }

    @Test
    void existingOutputAndFailedExportsDoNotPublishPartialFiles() throws Exception {
        PlanSet plans = generate(":Student rdfs:subClassOf :Person .");
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("alice", "Student"), .5, false);
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        var engine = engine(plans, input);
        Path existing = temporary.resolve("existing.ttl");
        Files.writeString(existing, "preserve");
        assertThrows(IllegalArgumentException.class, () -> MaterializedTurtle.write(plans, input, engine, existing));
        assertEquals("preserve", Files.readString(existing));
        Graph other = GraphMemFactory.createDefaultGraph();
        annotate(other, type("bob", "Student"), .5, false);
        Path failed = temporary.resolve("failed.ttl");
        assertThrows(IllegalArgumentException.class,
                () -> MaterializedTurtle.write(plans, AnnotatedGraph.of(other, AnnotatedGraph.PROB), engine, failed));
        assertFalse(Files.exists(failed));
        try (var files = Files.list(temporary)) {
            assertFalse(files.anyMatch(p -> p.getFileName().toString().startsWith(".probmat-turtle-")));
        }
    }
}
