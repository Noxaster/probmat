package org.probmat.controls;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.List;
import java.util.Map;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.controls.CombinationRun.Combination;
import org.probmat.controls.CombinationRun.Scores;
import org.probmat.controls.CombinationRun.Settings;
import org.probmat.io.AnnotatedGraph;

/**
 * The propagation of {@link CombinationRun} on examples small enough to compute by hand. The comment of each test
 * works out the expected values of max and noisy-or.
 */
public class TestCombinationHand {
    static final String EX = "http://ex.org/o#";
    static final Node BOT = NodeFactory.createURI(EX + "_bot");
    static final double EPS = 1e-12;

    static Node ex(String local) {
        return NodeFactory.createURI(EX + local);
    }

    static Triple type(String x, String c) {
        return Triple.create(ex(x), RDF.type.asNode(), ex(c));
    }

    static Triple rel(String x, String p, String y) {
        return Triple.create(ex(x), ex(p), ex(y));
    }

    /** Rules in Jena syntax, with ex:name standing for the IRI of the example namespace. */
    static List<Rule> rules(String... rules) {
        return Rule.parseRules(String.join("\n", rules).replaceAll("ex:(\\w+)", "<" + EX + "$1>"));
    }

    /** An ABox from triples and their probabilities, the annotations as triple terms in subject position. */
    static AnnotatedGraph abox(Object... factsAndProbabilities) {
        Graph g = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < factsAndProbabilities.length; i += 2) {
            Triple t = (Triple) factsAndProbabilities[i];
            double p = (Double) factsAndProbabilities[i + 1];
            g.add(t);
            g.add(Triple.create(NodeFactory.createTripleTerm(t), AnnotatedGraph.PROB, NodeFactory.createLiteralByValue(p)));
        }
        return AnnotatedGraph.of(g, AnnotatedGraph.PROB);
    }

    static Scores scores(List<Rule> rules, AnnotatedGraph abox, Combination c) {
        return scores(rules, abox, c, Settings.defaults());
    }

    static Scores scores(List<Rule> rules, AnnotatedGraph abox, Combination c, Settings settings) {
        Scores s = CombinationRun.scores(rules, abox, BOT, c, settings);
        assertTrue(s.propagation().converged(), c + " converges");
        return s;
    }

    static int derivations(Scores s, Triple t) {
        return s.graph().derivations(s.graph().indexOf(t));
    }

    /** A(a) = 0.8, A -> B, B -> C: one derivation per fact, so every fact keeps 0.8, and each is evaluated once. */
    @Test
    public void chain() {
        List<Rule> rules = rules("[r1: (?x rdf:type ex:A) -> (?x rdf:type ex:B)]",
                "[r2: (?x rdf:type ex:B) -> (?x rdf:type ex:C)]");
        AnnotatedGraph abox = abox(type("a", "A"), 0.8);
        for (Combination c : Combination.values()) {
            Scores s = scores(rules, abox, c);
            assertEquals(3, s.graph().size());
            for (String cls : List.of("A", "B", "C")) {
                assertEquals(0.8, s.score(type("a", cls)), EPS, c + " " + cls);
            }
            assertEquals(3, s.propagation().evaluations(), "bodies come before their heads");
        }
    }

    /**
     * P(a) = 0.5, Q(a) = 0.6, R(a) = 0.7, P and Q -> S, P and R -> S: two derivations of S that share P(a), with
     * products 0.3 and 0.35. noisy-or: 1 - 0.7 * 0.65 = 0.545; max: 0.35.
     */
    @Test
    public void diamond() {
        List<Rule> rules = rules("[r1: (?x rdf:type ex:P) (?x rdf:type ex:Q) -> (?x rdf:type ex:S)]",
                "[r2: (?x rdf:type ex:P) (?x rdf:type ex:R) -> (?x rdf:type ex:S)]");
        AnnotatedGraph abox = abox(type("a", "P"), 0.5, type("a", "Q"), 0.6, type("a", "R"), 0.7);
        Scores nor = scores(rules, abox, Combination.NOISY_OR);
        assertEquals(0.545, nor.score(type("a", "S")), EPS);
        assertEquals(2, derivations(nor, type("a", "S")));
        assertEquals(0.35, scores(rules, abox, Combination.MAX).score(type("a", "S")), EPS);
    }

    /**
     * S(a) is asserted with 0.2 and derived from P(a) = 0.5. noisy-or: 1 - 0.8 * 0.5 = 0.6; max: 0.5. The rule
     * S and P -> S derives S from itself, and that derivation is left out.
     */
    @Test
    public void assertedAndDerived() {
        List<Rule> rules = rules("[r1: (?x rdf:type ex:P) -> (?x rdf:type ex:S)]",
                "[r2: (?x rdf:type ex:S) (?x rdf:type ex:P) -> (?x rdf:type ex:S)]");
        AnnotatedGraph abox = abox(type("a", "S"), 0.2, type("a", "P"), 0.5);
        Scores nor = scores(rules, abox, Combination.NOISY_OR);
        assertEquals(0.6, nor.score(type("a", "S")), EPS);
        assertEquals(1, derivations(nor, type("a", "S")));
        assertEquals(1L, nor.graph().counts().get("derivations_dropped_head_in_body"));
        Scores max = scores(rules, abox, Combination.MAX);
        assertEquals(0.5, max.score(type("a", "S")), EPS);
        assertEquals(0.5, max.score(type("a", "P")), EPS);
    }

    /**
     * Two rules with the same body, and a rule that repeats its premise, all derive S(a) from {P(a)}: one derivation,
     * so S keeps 0.5 under both rules instead of 1 - 0.5^3.
     */
    @Test
    public void theSameBodyCountsOnce() {
        List<Rule> rules = rules("[r1: (?x rdf:type ex:P) -> (?x rdf:type ex:S)]",
                "[r2: (?x rdf:type ex:P) -> (?x rdf:type ex:S)]",
                "[r3: (?x rdf:type ex:P) (?x rdf:type ex:P) -> (?x rdf:type ex:S)]");
        AnnotatedGraph abox = abox(type("a", "P"), 0.5);
        for (Combination c : Combination.values()) {
            Scores s = scores(rules, abox, c);
            assertEquals(0.5, s.score(type("a", "S")), EPS, c.mode());
            assertEquals(1, derivations(s, type("a", "S")));
            assertTrue((Long) s.graph().counts().get("derivations_duplicate") >= 2);
        }
    }

    /**
     * knows(a, b) = 0.5 with knows symmetric: each direction derives the other. noisy-or: v = 1 - 0.5 * (1 - v) has
     * the least fixpoint 1 for both directions; max: v = max(0.5, v) gives 0.5 for both.
     */
    @Test
    public void cycleOfASymmetricProperty() {
        List<Rule> rules = rules("[s: (?x ex:knows ?y) -> (?y ex:knows ?x)]");
        AnnotatedGraph abox = abox(rel("a", "knows", "b"), 0.5);
        Scores nor = scores(rules, abox, Combination.NOISY_OR);
        assertEquals(1.0, nor.score(rel("a", "knows", "b")), 1e-9);
        assertEquals(1.0, nor.score(rel("b", "knows", "a")), 1e-9);
        Scores max = scores(rules, abox, Combination.MAX);
        assertEquals(0.5, max.score(rel("a", "knows", "b")), EPS);
        assertEquals(0.5, max.score(rel("b", "knows", "a")), EPS);
    }

    /**
     * P(a, b) = 0.5, C(b) = 0.4, C(a) = 0.3 and P(x, y), C(y) -> P(y, x): P(b, a) has the derivation {P(a, b), C(b)}
     * and P(a, b) the derivation {P(b, a), C(a)}. noisy-or: v(ba) = 0.4 v(ab) and v(ab) = 1 - 0.5 (1 - 0.3 v(ba)), so
     * v(ab) = 0.5 / 0.94 and v(ba) = 0.2 / 0.94; max: v(ab) = max(0.5, 0.3 v(ba)) = 0.5 and v(ba) = 0.2.
     */
    @Test
    public void cycleWithAGuard() {
        List<Rule> rules = rules("[g: (?x ex:P ?y) (?y rdf:type ex:C) -> (?y ex:P ?x)]");
        AnnotatedGraph abox = abox(rel("a", "P", "b"), 0.5, type("b", "C"), 0.4, type("a", "C"), 0.3);
        Scores nor = scores(rules, abox, Combination.NOISY_OR);
        assertEquals(0.5 / 0.94, nor.score(rel("a", "P", "b")), EPS);
        assertEquals(0.2 / 0.94, nor.score(rel("b", "P", "a")), EPS);
        Scores max = scores(rules, abox, Combination.MAX);
        assertEquals(0.5, max.score(rel("a", "P", "b")), EPS);
        assertEquals(0.2, max.score(rel("b", "P", "a")), EPS);
    }

    /**
     * P transitive with P(a, b) = 0.9, P(b, c) = 0.8, P(c, d) = 0.7. The closure module computes the pairs, so their
     * derivations are virtual: P(a, c) from {ab, bc}, P(b, d) from {bc, cd}, P(a, d) from {ab, bd} and {ac, cd}.
     * noisy-or: ac = 0.72, bd = 0.56, ad = 1 - (1 - 0.9 * 0.56) (1 - 0.72 * 0.7) = 1 - 0.496^2 = 0.753984;
     * max: ac = 0.72, bd = 0.56, ad = 0.504.
     */
    @Test
    public void transitiveChainWithUncertainEdges() {
        List<Rule> rules = rules("[t: (?x ex:P ?y) (?y ex:P ?z) -> (?x ex:P ?z)]");
        AnnotatedGraph abox = abox(rel("a", "P", "b"), 0.9, rel("b", "P", "c"), 0.8, rel("c", "P", "d"), 0.7);
        Scores nor = scores(rules, abox, Combination.NOISY_OR);
        assertEquals(6, nor.graph().size());
        assertEquals(0.72, nor.score(rel("a", "P", "c")), EPS);
        assertEquals(0.56, nor.score(rel("b", "P", "d")), EPS);
        assertEquals(1 - 0.496 * 0.496, nor.score(rel("a", "P", "d")), EPS);
        assertEquals(2, derivations(nor, rel("a", "P", "d")));
        assertEquals(4L, nor.graph().counts().get("virtual_derivations"));
        assertEquals(4L, nor.graph().counts().get("derivations_virtual_kept"));
        Scores max = scores(rules, abox, Combination.MAX);
        assertEquals(0.72, max.score(rel("a", "P", "c")), EPS);
        assertEquals(0.56, max.score(rel("b", "P", "d")), EPS);
        assertEquals(0.504, max.score(rel("a", "P", "d")), EPS);
    }

    /**
     * S symmetric and transitive with S(a, b) = 0.5 and S(b, c) = 0.4. No other rule reads S, so its closure, all
     * nine pairs over {a, b, c}, stays in the closure module and the symmetric derivations of the pairs that RETE never
     * sees are virtual. max: ab = ba = 0.5, bc = cb = 0.4, ac = ca = 0.2, aa = bb = 0.25 (through b and a), cc = 0.16;
     * noisy-or: every pair lies on a cycle through an asserted pair and goes to 1.
     */
    @Test
    public void symmetricTransitiveProperty() {
        List<Rule> rules = rules("[t: (?x ex:S ?y) (?y ex:S ?z) -> (?x ex:S ?z)]", "[s: (?x ex:S ?y) -> (?y ex:S ?x)]");
        AnnotatedGraph abox = abox(rel("a", "S", "b"), 0.5, rel("b", "S", "c"), 0.4);
        Map<String, Double> expected = Map.of("ab", 0.5, "ba", 0.5, "bc", 0.4, "cb", 0.4, "ac", 0.2, "ca", 0.2,
                "aa", 0.25, "bb", 0.25, "cc", 0.16);
        Scores max = scores(rules, abox, Combination.MAX);
        assertEquals(9, max.graph().size());
        Scores nor = scores(rules, abox, Combination.NOISY_OR);
        expected.forEach((pair, v) -> {
            Triple t = rel(pair.substring(0, 1), "S", pair.substring(1));
            assertEquals(v, max.score(t), EPS, "max " + pair);
            assertEquals(1.0, nor.score(t), 1e-9, "noisy-or " + pair);
        });
    }

    /**
     * P transitive, P(a, b) = P(b, c) = P(c, d) = 1, P(d, e) = 0.5, Good(c) = 0.6, Good(e) = 0.4, and
     * P(x, y), Good(y) -> Near(x). The six pairs among a, b, c, d follow from the certain triples alone and score 1
     * without expansion. noisy-or: de = ce = 0.5, be = 1 - 0.5^2 = 0.75, ae = 1 - 0.25 * 0.5 * 0.5 = 0.9375,
     * Near(a) = 1 - 0.4 * (1 - 0.375) = 0.75, Near(b) = 1 - 0.4 * 0.7 = 0.72, Near(c) = Near(d) = 0.2; max: de = ce =
     * be = ae = 0.5, Near(a) = Near(b) = 0.6, Near(c) = Near(d) = 0.2. Without the shortcut every value is the same.
     */
    @Test
    public void certainClosurePairsAreNotExpanded() {
        List<Rule> rules = rules("[t: (?x ex:P ?y) (?y ex:P ?z) -> (?x ex:P ?z)]",
                "[n: (?x ex:P ?y) (?y rdf:type ex:Good) -> (?x rdf:type ex:Near)]");
        AnnotatedGraph abox = abox(rel("a", "P", "b"), 1.0, rel("b", "P", "c"), 1.0, rel("c", "P", "d"), 1.0,
                rel("d", "P", "e"), 0.5, type("c", "Good"), 0.6, type("e", "Good"), 0.4);
        Map<Triple, Double> noisyOr = Map.of(rel("d", "P", "e"), 0.5, rel("c", "P", "e"), 0.5, rel("b", "P", "e"), 0.75,
                rel("a", "P", "e"), 0.9375, type("a", "Near"), 0.75, type("b", "Near"), 0.72, type("c", "Near"), 0.2,
                type("d", "Near"), 0.2);
        Map<Triple, Double> max = Map.of(rel("d", "P", "e"), 0.5, rel("c", "P", "e"), 0.5, rel("b", "P", "e"), 0.5,
                rel("a", "P", "e"), 0.5, type("a", "Near"), 0.6, type("b", "Near"), 0.6, type("c", "Near"), 0.2,
                type("d", "Near"), 0.2);
        List<Triple> certain = List.of(rel("a", "P", "b"), rel("b", "P", "c"), rel("c", "P", "d"), rel("a", "P", "c"),
                rel("b", "P", "d"), rel("a", "P", "d"));
        for (Combination c : Combination.values()) {
            Scores on = scores(rules, abox, c, Settings.defaults());
            Scores off = scores(rules, abox, c, Settings.defaults().withCertainShortcut(false));
            assertEquals(6L, on.graph().counts().get("certain_closure_pairs_not_expanded"));
            assertEquals(0L, off.graph().counts().get("certain_closure_pairs_not_expanded"));
            for (Triple t : certain) {
                assertTrue(on.graph().certain(on.graph().indexOf(t)), t.toString());
                assertEquals(0, derivations(on, t), "a certain fact keeps no derivation");
                assertEquals(1.0, on.score(t));
                assertEquals(1.0, off.score(t));
            }
            (c == Combination.MAX ? max : noisyOr).forEach((t, v) -> assertEquals(v, on.score(t), EPS, c + " " + t));
            assertEquals(on.asMap(), off.asMap(), c + ": the shortcut changes no score");
            assertTrue((Long) on.graph().counts().get("virtual_derivations")
                    < (Long) off.graph().counts().get("virtual_derivations"));
        }
    }
}
