package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.BasicForwardRuleInfGraph;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.RunningExample;

public class TestTransitiveMaterializer {
    static final String EX = RunningExample.EX;
    static final Node P = uri("P");
    static final Node S = uri("S");
    static final Node R = uri("R");
    static final Node TYPE = RDF.type.asNode();
    static final Node LOOP = uri("Loop");
    static final String TRANS = "[trans: (?x <" + EX + "P> ?y) (?y <" + EX + "P> ?z) -> (?x <" + EX + "P> ?z)]\n";
    static final String DOM = "[dom: (?x <" + EX + "P> ?y) -> (?x <" + RDF.type.getURI() + "> <" + EX + "A>)]\n";
    static final String FLIP = "[flip: (?x <" + EX + "P> ?y) (?y <" + RDF.type.getURI() + "> <" + EX + "Loop>) -> (?y <" + EX + "P> ?x)]\n";
    static final String SUB = "[sub: (?x <" + EX + "S> ?y) -> (?x <" + EX + "P> ?y)]\n";
    static final String SYM = "[sym: (?x <" + EX + "S> ?y) -> (?y <" + EX + "S> ?x)]\n";
    static final String LINK = "[link: (?x <" + EX + "P> ?y) (?y <" + EX + "R> ?z) -> (?x <" + EX + "P> ?z)]\n";

    static Node uri(String local) {
        return NodeFactory.createURI(EX + local);
    }

    static Node n(int i) {
        return uri("n" + i);
    }

    record Run(Set<Triple> contents, long firings) {}

    static Run stock(String rules, Graph data) {
        GenericRuleReasoner reasoner = new GenericRuleReasoner(Rule.parseRules(rules));
        reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
        BasicForwardRuleInfGraph inf = (BasicForwardRuleInfGraph) reasoner.bind(data);
        inf.prepare();
        return new Run(new HashSet<>(inf.find(Node.ANY, Node.ANY, Node.ANY).toList()), inf.getNRulesFired());
    }

    static Run module(TransitiveMaterializer m) {
        BasicForwardRuleInfGraph inf = m.run();
        return new Run(new HashSet<>(inf.find(Node.ANY, Node.ANY, Node.ANY).toList()), inf.getNRulesFired());
    }

    static Graph randomGraph(Random rnd, int nodes, double pEdge, boolean extras) {
        Graph g = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < nodes; i++) {
            for (int j = 0; j < nodes; j++) {
                if (i != j && rnd.nextDouble() < pEdge) {
                    g.add(Triple.create(n(i), P, n(j)));
                }
                if (extras && i != j && rnd.nextDouble() < pEdge / 3) {
                    g.add(Triple.create(n(i), rnd.nextBoolean() ? S : R, n(j)));
                }
            }
            if (extras && rnd.nextDouble() < 0.2) {
                g.add(Triple.create(n(i), TYPE, LOOP));
            }
        }
        return g;
    }

    @Test
    public void splitRecognisesExactlyTheTransitivityRule() {
        List<Rule> rules = Rule.parseRules(TRANS + DOM
            + "[swapped: (?b <" + EX + "Q> ?c) (?a <" + EX + "Q> ?b) -> (?a <" + EX + "Q> ?c)]\n"
            + "[reversed: (?x <" + EX + "T> ?y) (?y <" + EX + "T> ?z) -> (?z <" + EX + "T> ?x)]\n"
            + "[mixed: (?x <" + EX + "T> ?y) (?y <" + EX + "U> ?z) -> (?x <" + EX + "T> ?z)]\n"
            + "[guarded: (?x <" + EX + "V> ?y) (?y <" + EX + "V> ?z) notEqual(?x, ?z) -> (?x <" + EX + "V> ?z)]\n");
        TransitiveMaterializer.Split split = TransitiveMaterializer.split(rules);
        assertEquals(List.of(P, uri("Q")), split.transitive());
        assertEquals(List.of("dom", "reversed", "mixed", "guarded"),
            split.others().stream().map(Rule::getName).toList());
        assertNull(TransitiveMaterializer.transitiveProperty(split.others().get(1)));
    }

    @Test
    public void closureMatchesStockReteOnRandomGraphs() {
        Random rnd = new Random(7);
        for (int round = 0; round < 40; round++) {
            Graph data = randomGraph(rnd, 4 + rnd.nextInt(6), 0.3, false);
            Run expected = stock(TRANS + DOM, data);
            TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(TRANS + DOM), data, null);
            assertEquals(expected.contents(), module(m).contents(), "graph " + round);
        }
    }

    @Test
    public void roundsInterleaveWithTheOtherRules() {
        String rules = TRANS + DOM + FLIP + SUB + SYM + LINK;
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(Triple.create(uri("a"), P, uri("b")));
        data.add(Triple.create(uri("b"), P, uri("c")));
        data.add(Triple.create(uri("c"), TYPE, LOOP));
        TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(rules), data, null);
        assertEquals(stock(rules, data).contents(), module(m).contents());
        assertTrue(m.rounds() >= 2, "flip derives the edge c P a from the closure pair a P c: " + m.rounds());

        Random rnd = new Random(11);
        int multiRound = 0;
        for (int round = 0; round < 40; round++) {
            Graph g = randomGraph(rnd, 4 + rnd.nextInt(5), 0.2, true);
            TransitiveMaterializer mm = new TransitiveMaterializer(Rule.parseRules(rules), g, null);
            assertEquals(stock(rules, g).contents(), module(mm).contents(), "graph " + round);
            if (mm.rounds() >= 2) {
                multiRound++;
            }
        }
        assertTrue(multiRound > 0, "some random graphs need several rounds");
    }

    @Test
    public void closurePairsDerivedByOtherRulesAreEdges() {
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(Triple.create(uri("a"), P, uri("b")));
        data.add(Triple.create(uri("b"), P, uri("c")));
        data.add(Triple.create(uri("a"), S, uri("c")));
        TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(TRANS + SUB), data, null);
        m.run();
        Triple ac = Triple.create(uri("a"), P, uri("c"));
        assertTrue(m.edges(P).contains(ac), "a P c is derived from a S c");
        assertTrue(m.closurePairs(P).isEmpty(), "the closure adds nothing");
    }

    static final String SYMP = "[symp: (?x <" + EX + "P> ?y) -> (?y <" + EX + "P> ?x)]\n";
    static final String TRANSQ = "[transq: (?x <" + EX + "Q> ?y) (?y <" + EX + "Q> ?z) -> (?x <" + EX + "Q> ?z)]\n";
    static final String SYMQ = "[symq: (?x <" + EX + "Q> ?y) -> (?y <" + EX + "Q> ?x)]\n";
    static final String SUBQ = "[subq: (?x <" + EX + "R> ?y) -> (?x <" + EX + "Q> ?y)]\n";
    static final Node Q = uri("Q");

    /** The materialization of the module, as a set, after checking find patterns, contains and size against it. */
    static Set<Triple> viewContents(TransitiveMaterializer m) {
        m.run();
        Graph g = m.materialization();
        Set<Triple> all = new HashSet<>(g.find(Node.ANY, Node.ANY, Node.ANY).toList());
        assertEquals(all.size(), g.size(), "size");
        for (Triple t : all) {
            assertTrue(g.contains(t), "contains " + t);
            assertTrue(g.find(t.getSubject(), t.getPredicate(), Node.ANY).toList().contains(t), "find (s, p, ?) " + t);
            assertTrue(g.find(Node.ANY, t.getPredicate(), t.getObject()).toList().contains(t), "find (?, p, o) " + t);
            assertTrue(g.find(Node.ANY, Node.ANY, t.getObject()).toList().contains(t), "find (?, ?, o) " + t);
        }
        for (Node p : List.of(P, Q)) {
            List<Triple> byP = g.find(Node.ANY, p, Node.ANY).toList();
            assertEquals(new HashSet<>(byP).size(), byP.size(), "no duplicates for " + p);
        }
        assertTrue(!g.contains(Triple.create(uri("nowhere"), P, uri("nowhere"))));
        return all;
    }

    @Test
    public void viewClosuresMatchStockReteOnRandomGraphs() {
        Random rnd = new Random(13);
        String undirected = TRANS + SYMP;
        String directed = TRANSQ + SUBQ;
        String mixed = TRANS + SYMP + TRANSQ + SYMQ + DOM.replace("<" + EX + "P>", "<" + EX + "Q>");
        int views = 0;
        for (int round = 0; round < 60; round++) {
            Graph data = randomGraph(rnd, 3 + rnd.nextInt(8), 0.15 + 0.2 * rnd.nextDouble(), false);
            for (int i = 0; i < 6; i++) {
                if (rnd.nextBoolean()) {
                    data.add(Triple.create(n(rnd.nextInt(8)), rnd.nextBoolean() ? Q : R, n(rnd.nextInt(8))));
                }
            }
            for (String rules : List.of(undirected, directed, mixed)) {
                TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(rules), data, null);
                assertEquals(stock(rules, data).contents(), viewContents(m), "graph " + round + " rules " + rules);
                views += m.viewProperties().size();
            }
        }
        assertTrue(views > 100, "the view closures were used: " + views);
    }

    @Test
    public void aClosureThatAnotherRuleReadsFeedsRete() {
        TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(TRANS + SYMP + DOM),
                GraphMemFactory.createDefaultGraph(), null);
        assertTrue(m.viewProperties().isEmpty(), "dom reads P");
        TransitiveMaterializer v = new TransitiveMaterializer(Rule.parseRules(TRANS + SYMP + SUB),
                GraphMemFactory.createDefaultGraph(), null);
        assertEquals(Set.of(P), v.viewProperties(), "only the symmetry rule reads P");
    }

    @Test
    public void switchingTheViewOffGivesTheSameMaterialization() {
        Random rnd = new Random(17);
        String rules = TRANS + SYMP + TRANSQ + SUBQ;
        String old = System.getProperty("probmat.closureView");
        try {
            for (int round = 0; round < 30; round++) {
                Graph data = randomGraph(rnd, 3 + rnd.nextInt(7), 0.25, true);
                System.clearProperty("probmat.closureView");
                TransitiveMaterializer view = new TransitiveMaterializer(Rule.parseRules(rules), data, null);
                Set<Triple> withView = viewContents(view);
                System.setProperty("probmat.closureView", "false");
                TransitiveMaterializer fed = new TransitiveMaterializer(Rule.parseRules(rules), data, null);
                assertTrue(fed.viewProperties().isEmpty());
                assertEquals(withView, viewContents(fed), "graph " + round);
                assertEquals(withView, stock(rules, data).contents(), "graph " + round);
            }
        } finally {
            if (old == null) {
                System.clearProperty("probmat.closureView");
            } else {
                System.setProperty("probmat.closureView", old);
            }
        }
    }

    @Test
    public void aSymmetricClosureContainsEveryPairOfItsComponent() {
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(Triple.create(n(0), P, n(1)));
        data.add(Triple.create(n(1), P, n(2)));
        data.add(Triple.create(n(5), P, n(5)));
        TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(TRANS + SYMP), data, null);
        Set<Triple> got = viewContents(m);
        assertEquals(stock(TRANS + SYMP, data).contents(), got);
        assertEquals(9 + 1, got.stream().filter(t -> t.getPredicate().equals(P)).count(), "3 x 3 pairs and the loop");
        assertEquals(9 + 1 - 2 - 2 - 1, m.closurePairs(P).size(), "minus the two edges, their reverses, and the loop");
        assertTrue(m.closurePairs(P).contains(Triple.create(n(2), P, n(0))));
        assertTrue(!m.closurePairs(P).contains(Triple.create(n(0), P, n(1))), "an edge is no closure pair");
    }

    @Test
    public void firingsGrowQuadraticallyInsteadOfCubically() {
        for (int k : new int[] {8, 16, 32}) {
            Graph chain = GraphMemFactory.createDefaultGraph();
            for (int i = 0; i + 1 < k; i++) {
                chain.add(Triple.create(n(i), P, n(i + 1)));
            }
            Run expected = stock(TRANS + DOM, chain);
            List<Rule> seen = new ArrayList<>();
            TransitiveMaterializer m = new TransitiveMaterializer(Rule.parseRules(TRANS + DOM), chain,
                (rule, env, head, fresh) -> seen.add(rule));
            Run got = module(m);
            assertEquals(expected.contents(), got.contents());
            long pairs = (long) k * (k - 1) / 2;
            long paths = (long) k * (k - 1) * (k - 2) / 6;
            assertEquals(pairs + paths, expected.firings(), "stock: one dom firing per pair, one trans firing per path");
            assertEquals(pairs, got.firings(), "module: dom firings only");
            assertEquals(pairs, seen.size());
            assertEquals(1, m.rounds());
            assertEquals(k - 1, m.edges(P).size());
            assertEquals(pairs - (k - 1), m.closurePairs(P).size());
        }
    }
}
