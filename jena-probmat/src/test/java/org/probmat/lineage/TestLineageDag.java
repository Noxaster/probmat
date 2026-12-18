package org.probmat.lineage;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.probmat.RunningExample.*;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.function.Predicate;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;

public class TestLineageDag {

    static LineageDag dag(LineageScope scope, String rules, Graph data) {
        LineageRecorder rec = TestLineageRecorder.materialize(scope, rules, data);
        return LineageDag.build(rec, data::contains);
    }

    /** Check lin(t) against an expected formula in every world over the given asserted triples. */
    static void assertEquivalent(LineageDag dag, Triple t, List<Triple> vars, Predicate<Set<Triple>> expected) {
        int node = dag.root(t);
        assertTrue(node >= 0, "no lineage for " + t);
        for (int mask = 0; mask < (1 << vars.size()); mask++) {
            List<Triple> world = new ArrayList<>();
            for (int i = 0; i < vars.size(); i++) {
                if ((mask & (1 << i)) != 0) {
                    world.add(vars.get(i));
                }
            }
            Set<Triple> w = Set.copyOf(world);
            assertEquals(expected.test(w), dag.eval(node, w::contains), "world " + world);
        }
    }

    @Test
    public void employedAliceIsWorksAtAndEitherLocation() {
        LineageDag dag = dag(LineageScope.all(), RULES, abox());
        assertEquivalent(dag, employedAlice, List.of(w, l1, l2, r),
            s -> s.contains(w) && (s.contains(l1) || s.contains(l2)));
        assertEquals(Set.of(w, l1, l2), dag.leaves(dag.root(employedAlice)));
    }

    @Test
    public void bottomIsTheConflictOfEmployedAndRetired() {
        LineageDag dag = dag(LineageScope.all(), RULES, abox());
        assertEquivalent(dag, bottom, List.of(w, l1, l2, r),
            s -> s.contains(w) && (s.contains(l1) || s.contains(l2)) && s.contains(r));
        int employed = dag.root(employedAlice);
        int[] kids = dag.children(dag.root(bottom));
        assertTrue(java.util.Arrays.stream(kids).anyMatch(k -> k == employed),
            "the lineage of bottom shares the node of Employed(alice)");
    }

    @Test
    public void symmetricPropertyCycleIsTheDisjunctionOfBothDirections() {
        Node knows = node("knows");
        Node a = node("a");
        Node b = node("b");
        String rules = "[sym: (?x <" + EX + "knows> ?y) -> (?y <" + EX + "knows> ?x)]";
        Triple ab = Triple.create(a, knows, b);
        Triple ba = Triple.create(b, knows, a);

        Graph both = GraphMemFactory.createDefaultGraph();
        both.add(ab);
        both.add(ba);
        LineageDag dag = dag(LineageScope.all(), rules, both);
        assertEquivalent(dag, ab, List.of(ab, ba), s -> s.contains(ab) || s.contains(ba));
        assertEquivalent(dag, ba, List.of(ab, ba), s -> s.contains(ab) || s.contains(ba));
        assertEquals(dag.root(ab), dag.root(ba), "one lineage for the component");

        Graph one = GraphMemFactory.createDefaultGraph();
        one.add(ab);
        LineageDag dag1 = dag(LineageScope.all(), rules, one);
        assertEquivalent(dag1, ba, List.of(ab), s -> s.contains(ab));
        assertEquals(LineageDag.LEAF, dag1.kind(dag1.root(ab)));
    }

    @Test
    public void derivedTriplesOutsideTheScopeBecomeReferences() {
        LineageDag dag = dag(LineageScope.of(List.of(Employed), List.of()), RULES, abox());
        int node = dag.root(employedAlice);
        assertEquals(LineageDag.OR, dag.kind(node));
        assertEquals(Set.of(worksInDublin, worksInIreland), dag.references(node));
        assertTrue(dag.leaves(node).isEmpty());
        assertEquivalent(dag, employedAlice, List.of(worksInDublin, worksInIreland),
            s -> s.contains(worksInDublin) || s.contains(worksInIreland));
    }

    @Test
    public void cycleThroughAMultiBodyDerivationIsUnrolled() {
        Node rel = node("r");
        Node a = node("a");
        Node b = node("b");
        Node c = node("c");
        Node A = node("A");
        String rules = "[back: (?x <" + EX + "r> ?y) (?y <" + RDF.type.getURI() + "> <" + EX + "A>) -> (?x <"
            + RDF.type.getURI() + "> <" + EX + "A>)]";
        Triple ab = Triple.create(a, rel, b);
        Triple bc = Triple.create(b, rel, c);
        Triple ca = Triple.create(c, rel, a);
        Triple aA = Triple.create(a, RDF.type.asNode(), A);
        Triple bA = Triple.create(b, RDF.type.asNode(), A);
        Triple cA = Triple.create(c, RDF.type.asNode(), A);
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(ab);
        data.add(bc);
        data.add(ca);
        data.add(aA);
        data.add(cA);
        LineageDag dag = dag(LineageScope.all(), rules, data);
        List<Triple> vars = List.of(ab, bc, ca, aA, cA);
        assertEquivalent(dag, aA, vars, s -> s.contains(aA) || s.contains(ab) && s.contains(bc) && s.contains(cA));
        assertEquivalent(dag, bA, vars, s -> s.contains(bc) && (s.contains(cA) || s.contains(ca) && s.contains(aA)));
        assertEquivalent(dag, cA, vars, s -> s.contains(cA) || s.contains(ca) && s.contains(aA));
        for (Triple t : List.of(aA, bA, cA)) {
            assertTrue(dag.references(dag.root(t)).isEmpty(), "no reference below " + t);
        }
    }

    @Test
    public void cycleEnteredOnceNeedsEveryLayer() {
        Node rel = node("r");
        Node A = node("A");
        String rules = "[back: (?x <" + EX + "r> ?y) (?y <" + RDF.type.getURI() + "> <" + EX + "A>) -> (?x <"
            + RDF.type.getURI() + "> <" + EX + "A>)]";
        int n = 4;
        List<Triple> edges = new ArrayList<>();
        List<Triple> types = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            edges.add(Triple.create(node("v" + i), rel, node("v" + ((i + 1) % n))));
            types.add(Triple.create(node("v" + i), RDF.type.asNode(), A));
        }
        Graph data = GraphMemFactory.createDefaultGraph();
        edges.forEach(data::add);
        data.add(types.get(0));
        LineageDag dag = dag(LineageScope.all(), rules, data);
        List<Triple> vars = new ArrayList<>(edges);
        vars.add(types.get(0));
        for (int i = 0; i < n; i++) {
            int from = i;
            assertEquivalent(dag, types.get(i), vars, s -> {
                boolean holds = s.contains(types.get(0));
                for (int j = from; j > 0 && j < n; j++) {
                    holds &= s.contains(edges.get(j));
                }
                return holds;
            });
        }
    }

    @Test
    public void identicalSubformulasAreShared() {
        Graph data = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < 3; i++) {
            data.add(Triple.create(node("p" + i), worksAt, uni));
        }
        data.add(l1);
        data.add(l2);
        LineageDag dag = dag(LineageScope.all(), RULES, data);
        assertEquals(3 + 2 + 3 * (2 + 1), dag.size(), "5 leaves, and per person 2 AND nodes and 1 OR node");

        String twice = RULES + RULES.lines().findFirst().orElseThrow().replace("[worksIn:", "[worksInAgain:");
        LineageDag dag2 = dag(LineageScope.all(), twice, data);
        assertEquals(dag.size(), dag2.size(), "a second rule with the same body adds no node");
    }

    static Node node(String local) {
        return NodeFactory.createURI(EX + local);
    }
}
