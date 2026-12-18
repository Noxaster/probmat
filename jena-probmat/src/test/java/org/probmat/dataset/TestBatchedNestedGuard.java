package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.dataset.TestDatasetGuardedDirect.with;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.BatchedNestedGuard;
import org.probmat.plan.Guards;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;

/** Exercise the real compiler, guard selection, partition and both probability APIs. */
public class TestBatchedNestedGuard {
    private static PlanSet plans;
    private static List<Rule> rules;
    private static PlanSet.Relation senior;

    @BeforeAll
    static void generate(@TempDir Path output) throws IOException {
        PlanGenerator.generate(SmallDataset.familyDir("nesting").resolve("tbox.ttl"), output);
        plans = PlanSet.read(output);
        rules = Rule.parseRules(Files.readString(output.resolve("rules.jena")));
        senior = plans.relations().get("SeniorResearcher");
    }

    private static void annotate(Graph g, Triple fact, double p, boolean direct) {
        Node term = NodeFactory.createTripleTerm(fact);
        Node ref = direct ? term : NodeFactory.createBlankNode();
        if (!direct) g.add(Triple.create(ref, RDF.reifies.asNode(), term));
        g.add(Triple.create(ref, AnnotatedGraph.PROB,
                NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }

    @ParameterizedTest
    @ValueSource(strings = {"h0", "shared-certain", "tree"})
    void autoAndIndexMatchForcedSparqlAndWorldEnumeration(String name) {
        var truth = new SmallDataset.Instance("nesting", name).truth();
        for (String form : List.of("A", "B", "mixed")) {
            Graph g = GraphMemFactory.createDefaultGraph();
            truth.aboxProb().forEach((fact, p) -> {
                g.add(fact);
                if (!form.equals("A")) annotate(g, fact, p, true);
                if (!form.equals("B")) annotate(g, fact, p, false);
                if (form.equals("mixed")) annotate(g, fact, p, false);
            });
            AnnotatedGraph abox = AnnotatedGraph.of(g, AnnotatedGraph.PROB);
            int n = truth.aboxProb().size();
            assertEquals(truth.aboxProb(), abox.probabilities());
            assertEquals(switch (form) {
                case "A" -> List.of(n, 0);
                case "B" -> List.of(0, n);
                default -> List.of(2 * n, n);
            }, abox.annotationCounts());
            var reference = with(Map.of("probmat.guardEval", "sparql"), () -> new ProbMatEngine(plans, abox, rules));
            assertEquals(2.0, reference.timings().get("guard_sparql_relations"));
            assertEquals(0.0, reference.timings().get("guard_batch_relations"));
            for (var settings : List.of(Map.of("probmat.guardEval", "auto"), TestDatasetGuardedDirect.allOn())) {
                var engine = with(settings, () -> new ProbMatEngine(plans, abox, rules));
                assertEquals(1.0, engine.timings().get("guard_batch_relations"), "SeniorResearcher");
                assertEquals(1.0, engine.timings().get("guard_sparql_relations"), "LabMember");
                assertEquals(reference.guardViolators(), engine.guardViolators());
                assertEquals(!name.equals("h0"), engine.guardHolds(TestNestedGuards.senior("a")));
                for (var fact : truth.facts().values()) {
                    Triple t = fact.triple();
                    assertEquals(fact.pr(), engine.probability(t), 1e-9);
                    assertEquals(reference.probability(t), engine.probability(t), 1e-9);
                    assertEquals(reference.conditionalProbability(t).orElseThrow(),
                            engine.conditionalProbability(t).orElseThrow(), 1e-9);
                }
            }
        }
    }

    @Test
    void defaultBatchesAndGuardOffBypassesBothEvaluators() {
        String old = System.clearProperty("probmat.guardEval");
        try {
            var abox = AnnotatedGraph.read(new SmallDataset.Instance("nesting", "tree").abox().toString());
            var normal = new ProbMatEngine(plans, abox, rules);
            assertEquals("index", normal.switches().get("guardEval"));
            assertEquals(1.0, normal.timings().get("guard_batch_relations"));
            var off = with(Map.of("probmat.guards", "off"), () -> new ProbMatEngine(plans, abox, rules));
            assertEquals(0.0, off.timings().get("guard_batch_relations"));
            assertEquals(0.0, off.timings().get("guard_sparql_relations"));
            assertEquals(0.0, off.timings().get("guard_index_relations"));
            Triple target = TestNestedGuards.senior("a");
            assertTrue(normal.guardHolds(target));
            assertFalse(off.guardHolds(target));
            assertEquals(normal.probability(target), off.probability(target), 1e-9);
        } finally {
            if (old != null) System.setProperty("probmat.guardEval", old);
        }
    }

    @Test
    void rejectChangedQueriesAndIrisThatRequireResolution() {
        Graph g = GraphMemFactory.createDefaultGraph();
        String q = senior.guard().violatorsQuery();
        assertEquals(Set.of(), BatchedNestedGuard.tryEvaluate(q, g, t -> false).orElseThrow());
        for (String changed : List.of(q + " LIMIT 1", q.replace("&&", "||"), q.replace("?fo", "?other"),
                q.replaceFirst("authored", "other"), plans.relations().get("LabMember").guard().violatorsQuery())) {
            assertTrue(BatchedNestedGuard.tryEvaluate(changed, g, t -> false).isEmpty());
        }
        for (String local : List.of("Paper", "authored", "supervises")) {
            String iri = TestNestedGuards.EX + local;
            for (String other : List.of(local, "\\u0068" + iri.substring(1))) {
                assertTrue(BatchedNestedGuard.tryEvaluate(q.replace(iri, other), g, t -> false).isEmpty());
            }
        }
    }

    @Test
    void bothUnionBranchesMatchArqWithOverlappingRolesAndBlankNodes() {
        Random random = new Random(12142026);
        Node inner = NodeFactory.createURI(TestNestedGuards.EX + "authored");
        Node outer = NodeFactory.createURI(TestNestedGuards.EX + "supervises");
        Node paper = NodeFactory.createURI(TestNestedGuards.EX + "Paper");
        Node[] nodes = new Node[7];
        for (int i = 0; i < 6; i++) nodes[i] = NodeFactory.createURI("urn:n" + i);
        nodes[6] = NodeFactory.createBlankNode();
        for (int i = 0; i < 80; i++) {
            Graph g = GraphMemFactory.createDefaultGraph();
            Set<Triple> certain = new HashSet<>();
            for (Node x : nodes) {
                Triple type = Triple.create(x, RDF.type.asNode(), paper);
                if (random.nextBoolean()) g.add(type);
                if (random.nextBoolean()) certain.add(type);
                for (Node y : nodes) {
                    if (random.nextDouble() < 0.33) g.add(Triple.create(x, inner, y));
                    if (random.nextDouble() < 0.33) g.add(Triple.create(x, outer, y));
                }
            }
            assertEquals(Guards.violators(senior, g, certain::contains),
                    BatchedNestedGuard.tryEvaluate(senior.guard().violatorsQuery(), g, certain::contains).orElseThrow(),
                    "graph " + i);
        }
    }
}
