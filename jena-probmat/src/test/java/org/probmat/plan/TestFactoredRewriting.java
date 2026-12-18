package org.probmat.plan;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.io.AnnotatedGraph;
import org.probmat.prob.NotComputed;

public class TestFactoredRewriting {
    private static final String NS = "urn:courses:";
    private static Node node(String name) { return NodeFactory.createURI(NS + name); }
    private static Triple fact(String s, String p, String o) { return Triple.create(node(s), node(p), node(o)); }
    private static PlanSet.Atom atom(String name, String... terms) { return new PlanSet.Atom(name, List.of(terms)); }
    private static final List<List<PlanSet.Atom>> PAIRED = List.of(
            List.of(atom("takes", "#a", "?u"), atom("pairedWith", "?u", "?v")),
            List.of(atom("takes", "#a", "?u"), atom("pairedWith", "?v", "?u")));

    private static AnnotatedGraph annotated(Map<Triple, Double> facts, int mode) {
        Graph graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((fact, p) -> {
            if (p == 0.0) return;
            graph.add(fact);
            Node term = NodeFactory.createTripleTerm(fact);
            Node value = NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble);
            if (mode == 1 || mode == 2) graph.add(Triple.create(term, AnnotatedGraph.PROB, value));
            if (mode != 1) {
                for (int i = 0; i < (mode == 3 ? 2 : 1); i++) {
                    Node reifier = NodeFactory.createBlankNode();
                    graph.add(Triple.create(reifier, RDF.reifies.asNode(), term));
                    graph.add(Triple.create(reifier, AnnotatedGraph.PROB, value));
                }
            }
        });
        return AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
    }

    @Test
    public void symmetrySharesOneOriginalPairEventForAllAnnotations() {
        for (int mode = 0; mode < 4; mode++) {
            for (double takes : new double[] {0.0, 0.5, 1.0}) {
                AnnotatedGraph graph = annotated(Map.of(fact("alice", "takes", "db"), takes,
                        fact("alice", "takes", "dblab"), takes, fact("db", "pairedWith", "dblab"), 0.5), mode);
                FactoredRewriting.Result result = FactoredRewriting.evaluate(PAIRED, NS, node("alice"), null,
                        graph.asserted(), graph::probability, 1000);
                assertTrue(result.probability().isPresent());
                assertEquals((1.0 - (1.0 - takes) * (1.0 - takes)) * 0.5, result.probability().getAsDouble(), 1e-15);
            }
        }
    }

    @Test
    public void overlappingGroupsRequireTheExistingLineageFallback() {
        Map<Triple, Double> facts = Map.of(fact("alice", "takes", "db"), 0.5,
                fact("alice", "takes", "dblab"), 0.5, fact("alice", "takes", "ai"), 0.5,
                fact("db", "pairedWith", "dblab"), 0.5, fact("db", "pairedWith", "ai"), 0.5);
        for (int mode = 0; mode < 4; mode++) {
            AnnotatedGraph graph = annotated(facts, mode);
            assertTrue(FactoredRewriting.evaluate(PAIRED, NS, node("alice"), null,
                    graph.asserted(), graph::probability, 1000).probability().isEmpty());
        }
    }

    @Test
    public void independentJoinsAvoidTheDnfCartesianProduct() {
        Map<Triple, Double> facts = new LinkedHashMap<>();
        for (int i = 0; i < 50; i++) {
            facts.put(fact("alice", "takes", "course" + i), 0.02);
            facts.put(fact("alice", "teaches", "course" + i), 0.02);
        }
        List<List<PlanSet.Atom>> ucq = List.of(List.of(atom("takes", "#a", "?u"), atom("teaches", "#a", "?v")));
        for (int mode = 0; mode < 4; mode++) {
            AnnotatedGraph graph = annotated(facts, mode);
            assertThrows(NotComputed.class, () -> RewritingLineage.clauses(ucq, NS, node("alice"), null,
                    graph.asserted(), 32));
            FactoredRewriting.Result result = FactoredRewriting.evaluate(ucq, NS, node("alice"), null,
                    graph.asserted(), graph::probability, 2000);
            assertEquals(100, result.matches());
            assertEquals(Math.pow(1.0 - Math.pow(0.98, 50), 2), result.probability().orElseThrow(), 1e-14);
        }
    }

    @Test
    public void repeatedAtomsAndUnifyingVariablesKeepTheSameEvent() {
        AnnotatedGraph graph = annotated(Map.of(fact("alice", "takes", "db"), 0.5), 2);
        List<List<PlanSet.Atom>> ucq = List.of(List.of(atom("takes", "#a", "?u"), atom("takes", "#a", "?v")));
        assertEquals(0.5, FactoredRewriting.evaluate(ucq, NS, node("alice"), null,
                graph.asserted(), graph::probability, 100).probability().orElseThrow());
    }

    @Test
    public void acceptedRandomExpressionsMatchPossibleWorlds() {
        java.util.Random random = new java.util.Random(20261010);
        int accepted = 0;
        for (int round = 0; round < 100; round++) {
            Map<Triple, Double> facts = new LinkedHashMap<>();
            for (String course : List.of("db", "ai", "lab"))
                if (random.nextBoolean()) facts.put(fact("alice", "takes", course), 0.5);
            for (String a : List.of("db", "ai", "lab"))
                for (String b : List.of("db", "ai", "lab"))
                    if (!a.equals(b) && random.nextBoolean()) facts.put(fact(a, "pairedWith", b), 0.5);
            AnnotatedGraph graph = annotated(facts, round % 4);
            var result = FactoredRewriting.evaluate(PAIRED, NS, node("alice"), null,
                    graph.asserted(), graph::probability, 2000).probability();
            if (result.isEmpty()) continue;
            accepted++;
            var clauses = RewritingLineage.clauses(PAIRED, NS, node("alice"), null, graph.asserted(), 2000);
            List<Triple> variables = new java.util.ArrayList<>(facts.keySet());
            int satisfying = 0;
            for (int world = 0; world < (1 << variables.size()); world++) {
                java.util.Set<Triple> present = new java.util.HashSet<>();
                for (int i = 0; i < variables.size(); i++) if ((world & (1 << i)) != 0) present.add(variables.get(i));
                if (clauses.stream().anyMatch(present::containsAll)) satisfying++;
            }
            assertEquals((double) satisfying / (1 << variables.size()), result.getAsDouble(), 1e-15);
        }
        assertTrue(accepted >= 20);
    }
}
