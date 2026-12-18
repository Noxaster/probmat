package org.probmat.rete;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.reasoner.rulesys.impl.RETEEngine;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;

/**
 * {@link IndexedReteEngine} runs as Jena's {@link RETEEngine}, firing for firing: on random rule sets with many class
 * rules, type patterns with constant and variable classes, variable predicates, constant subjects, literal objects and
 * joins, the listener sees the same firings (rule, bindings, conclusion, freshness) in the same order, and the
 * deductions graph receives the same triples in the same order.
 */
public class TestIndexedReteEngine {
    static final String EX = "http://ex.org/o#";
    static final String TYPE = "<" + RDF.type.getURI() + ">";

    static String c(int i) {
        return "<" + EX + "C" + i + ">";
    }

    static String p(int i) {
        return "<" + EX + "P" + i + ">";
    }

    static Node node(String local) {
        return NodeFactory.createURI(EX + local);
    }

    /** A random rule set: class rules, and rules that read classes and properties in other ways. */
    static String rules(Random rnd, int classes, int properties, boolean wildcards) {
        StringBuilder sb = new StringBuilder();
        int n = 0;
        int classRules = 2 * classes;
        for (int i = 0; i < classRules; i++) {
            int a = rnd.nextInt(classes);
            int b = rnd.nextDouble() < 0.85 ? Math.min(classes - 1, a + 1 + rnd.nextInt(3)) : rnd.nextInt(classes);
            sb.append("[r").append(n++).append(": (?x ").append(TYPE).append(' ').append(c(a)).append(") -> (?x ")
                    .append(TYPE).append(' ').append(c(b)).append(")]\n");
            if (rnd.nextInt(4) == 0) {
                int q = rnd.nextInt(properties);
                switch (rnd.nextInt(7)) {
                    case 0 -> sb.append("[r").append(n++).append(": (?x ").append(p(q)).append(" ?y) -> (?y ")
                            .append(TYPE).append(' ').append(c(rnd.nextInt(classes))).append(")]\n");
                    case 1 -> sb.append("[r").append(n++).append(": (?x ").append(TYPE).append(' ')
                            .append(c(rnd.nextInt(classes))).append(") (?x ").append(p(q)).append(" ?y) -> (?y ")
                            .append(p(rnd.nextInt(properties))).append(" ?x)]\n");
                    case 2 -> sb.append("[r").append(n++).append(": (?x ").append(TYPE).append(' ')
                            .append(c(rnd.nextInt(classes))).append(") (?x ").append(TYPE).append(' ')
                            .append(c(rnd.nextInt(classes))).append(") -> (<").append(EX).append("_bot> <").append(EX)
                            .append("_bot> <").append(EX).append("_bot>)]\n");
                    case 3 -> sb.append("[r").append(n++).append(": (?x ").append(TYPE).append(" ?c) (?x ")
                            .append(p(q)).append(" ?y) -> (?y ").append(TYPE).append(" ?c)]\n");
                    case 4 -> sb.append("[r").append(n++).append(": (<").append(EX).append("i0> ").append(TYPE)
                            .append(' ').append(c(rnd.nextInt(classes))).append(") -> (<").append(EX).append("i1> ")
                            .append(TYPE).append(' ').append(c(rnd.nextInt(classes))).append(")]\n");
                    case 5 -> sb.append("[r").append(n++).append(": (?x ").append(p(q)).append(" 'lit') -> (?x ")
                            .append(TYPE).append(' ').append(c(rnd.nextInt(classes))).append(")]\n");
                    default -> {
                        if (wildcards) {
                            sb.append("[r").append(n++).append(": (?x ?p ").append(c(rnd.nextInt(classes)))
                                    .append(") -> (?x ").append(p(q)).append(" ?x)]\n");
                        }
                    }
                }
            }
        }
        sb.append("[t: (?x ").append(p(0)).append(" ?y) (?y ").append(p(0)).append(" ?z) -> (?x ").append(p(0))
                .append(" ?z)]\n");
        return sb.toString();
    }

    static Graph data(Random rnd, int individuals, int classes, int properties) {
        Graph g = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < individuals; i++) {
            Node x = node("i" + i);
            int types = rnd.nextInt(3);
            for (int k = 0; k < types; k++) {
                g.add(Triple.create(x, RDF.type.asNode(), node("C" + rnd.nextInt(classes))));
            }
            if (rnd.nextBoolean()) {
                g.add(Triple.create(x, node("P" + rnd.nextInt(properties)), node("i" + rnd.nextInt(individuals))));
            }
            if (rnd.nextInt(5) == 0) {
                g.add(Triple.create(x, node("P" + rnd.nextInt(properties)), NodeFactory.createLiteralString("lit")));
            }
        }
        return g;
    }

    record Firing(String rule, Triple head, boolean fresh, List<Triple> body) {}

    record Run(List<Firing> firings, List<Triple> deductions, long fired, Class<?> engine) {}

    static Run run(List<Rule> rules, Graph data, boolean indexed) {
        List<Firing> firings = new ArrayList<>();
        Boolean before = RecordingInfGraph.indexed;
        RecordingInfGraph.indexed = indexed;
        try {
            RecordingInfGraph g = RecordingInfGraph.create(rules, data, (rule, env, head, fresh) -> {
                List<Triple> body = new ArrayList<>();
                for (int i = 0; i < rule.bodyLength(); i++) {
                    if (rule.getBodyElement(i) instanceof TriplePattern tp) {
                        body.add(env.instantiate(tp));
                    }
                }
                firings.add(new Firing(rule.getName(), head, fresh, body));
            });
            g.prepare();
            return new Run(firings, g.getDeductionsGraph().find().toList(), g.getNRulesFired(),
                    g.ruleEngine().getClass());
        } finally {
            RecordingInfGraph.indexed = before;
        }
    }

    @Test
    public void theIndexedEngineFiresAsJenaDoes() {
        Random rnd = new Random(3);
        long firings = 0;
        for (int round = 0; round < 120; round++) {
            int classes = 3 + rnd.nextInt(30);
            int properties = 1 + rnd.nextInt(4);
            List<Rule> rules = Rule.parseRules(rules(rnd, classes, properties, round % 3 == 0));
            Graph data = data(rnd, 5 + rnd.nextInt(30), classes, properties);
            Run stock = run(rules, data, false);
            Run indexed = run(rules, data, true);
            assertEquals(RETEEngine.class, stock.engine());
            assertEquals(IndexedReteEngine.class, indexed.engine());
            assertEquals(stock.firings(), indexed.firings(), "round " + round);
            assertEquals(stock.deductions(), indexed.deductions(), "round " + round + ": deductions in order");
            assertEquals(stock.fired(), indexed.fired(), "round " + round);
            firings += stock.firings().size();
        }
        assertTrue(firings > 5000, "the rounds fire: " + firings);
    }

    @Test
    public void aTriplePassesOnlyTheFiltersThatCanMatchIt() {
        String rules = "[a: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ")]\n"
                + "[b: (?x " + TYPE + " ?k) (?x " + p(0) + " ?y) -> (?y " + TYPE + " ?k)]\n"
                + "[c: (?x " + TYPE + " " + c(2) + ") -> (?x " + TYPE + " " + c(3) + ")]\n"
                + "[d: (?x ?q " + c(1) + ") -> (?x " + p(1) + " ?x)]\n"
                + "[e: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(3) + ")]\n";
        Graph data = GraphMemFactory.createDefaultGraph();
        RecordingInfGraph g = RecordingInfGraph.create(Rule.parseRules(rules), data, null);
        g.prepare();
        IndexedReteEngine e = assertInstanceOf(IndexedReteEngine.class, g.ruleEngine());
        Node x = node("x");
        assertEquals(List.of(0, 1, 5, 4), toList(e.reached(Triple.create(x, RDF.type.asNode(), node("C1")))),
                "a, the first clause of b and e, then d with its variable predicate");
        assertEquals(List.of(1, 3), toList(e.reached(Triple.create(x, RDF.type.asNode(), node("C2")))));
        assertEquals(List.of(1), toList(e.reached(Triple.create(x, RDF.type.asNode(), node("C9")))));
        assertEquals(List.of(2), toList(e.reached(Triple.create(x, node("P0"), node("y")))));
    }

    static List<Integer> toList(int[] xs) {
        List<Integer> out = new ArrayList<>();
        for (int x : xs) {
            out.add(x);
        }
        return out;
    }

    @Test
    public void leftOutRulesNeverFire() {
        String rules = "[a: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ")]\n"
                + "[b: (?x " + TYPE + " " + c(2) + ") -> (?x " + TYPE + " " + c(3) + ")]\n";
        List<Rule> parsed = Rule.parseRules(rules);
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(Triple.create(node("x"), RDF.type.asNode(), node("C1")));
        List<String> fired = new ArrayList<>();
        RecordingInfGraph g = RecordingInfGraph.create(parsed, data, (rule, env, head, fresh) -> fired.add(rule.getName()),
                java.util.Set.of(parsed.get(1)));
        g.prepare();
        assertEquals(List.of("a"), fired);
        assertTrue(g.contains(node("x"), RDF.type.asNode(), node("C2")));
        assertEquals(1, ((IndexedReteEngine) g.ruleEngine()).leftOutCount());
    }
}
