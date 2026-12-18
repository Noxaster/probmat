package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.stream.Collectors;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.InfGraph;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.lineage.DerivationLog;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;

/**
 * The class hierarchy module against the materialization without it: on random hierarchies with cycles, rules that
 * read classes, domain, range and bottom rules, a transitive property and random recording scopes, the
 * materialization is the same set of triples, the class view answers find, contains and size as that set, and the
 * recorder holds the same triples under the same ids and the same derivations in the same order.
 */
public class TestClassHierarchy {
    static final String EX = "http://ex.org/o#";
    static final String TYPE = "<" + RDF.type.getURI() + ">";
    static final Node T = RDF.type.asNode();

    static Node node(String local) {
        return NodeFactory.createURI(EX + local);
    }

    static String c(int i) {
        return "<" + EX + "C" + i + ">";
    }

    static String p(int i) {
        return "<" + EX + "P" + i + ">";
    }

    static String rules(Random rnd, int classes, int properties, int readers) {
        StringBuilder sb = new StringBuilder();
        int n = 0;
        for (int a = 0; a < classes; a++) {
            int up = rnd.nextInt(3);
            for (int k = 0; k < up; k++) {
                int b = rnd.nextDouble() < 0.9 ? Math.min(classes - 1, a + 1 + rnd.nextInt(4)) : rnd.nextInt(classes);
                sb.append("[c").append(n++).append(": (?x ").append(TYPE).append(' ').append(c(a))
                        .append(") -> (?x ").append(TYPE).append(' ').append(c(b)).append(")]\n");
            }
        }
        for (int q = 0; q < properties; q++) {
            sb.append("[d").append(n++).append(": (?x ").append(p(q)).append(" ?y) -> (?x ").append(TYPE).append(' ')
                    .append(c(rnd.nextInt(classes))).append(")]\n");
            sb.append("[g").append(n++).append(": (?x ").append(p(q)).append(" ?y) -> (?y ").append(TYPE).append(' ')
                    .append(c(rnd.nextInt(classes))).append(")]\n");
        }
        for (int k = 0; k < readers; k++) {
            int a = rnd.nextInt(classes);
            switch (rnd.nextInt(3)) {
                case 0 -> sb.append("[x").append(n++).append(": (?x ").append(TYPE).append(' ').append(c(a))
                        .append(") (?x ").append(p(rnd.nextInt(properties))).append(" ?y) -> (?y ").append(TYPE)
                        .append(' ').append(c(rnd.nextInt(classes))).append(")]\n");
                case 1 -> sb.append("[b").append(n++).append(": (?x ").append(TYPE).append(' ').append(c(a))
                        .append(") (?x ").append(TYPE).append(' ').append(c(rnd.nextInt(classes))).append(") -> (<")
                        .append(EX).append("_bot> <").append(EX).append("_bot> <").append(EX).append("_bot>)]\n");
                default -> sb.append("[y").append(n++).append(": (?x ").append(TYPE).append(' ').append(c(a))
                        .append(") (?x ").append(p(rnd.nextInt(properties))).append(" ?y) -> (?x ")
                        .append(p(rnd.nextInt(properties))).append(" ?y)]\n");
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
                g.add(Triple.create(x, T, node("C" + rnd.nextInt(classes))));
            }
            if (rnd.nextInt(3) > 0) {
                g.add(Triple.create(x, node("P" + rnd.nextInt(properties)), node("i" + rnd.nextInt(individuals))));
            }
        }
        return g;
    }

    record Run(Set<Triple> materialization, Graph graph, LineageRecorder recorder, TransitiveMaterializer tm) {}

    static Run run(List<Rule> rules, Graph data, LineageScope scope, boolean module) {
        String before = System.getProperty("probmat.classHierarchy");
        if (!module) {
            System.setProperty("probmat.classHierarchy", "false");
        }
        // The bottom rules stay in RETE on both sides, so that the logs have the same order (TestGroundHeadRules).
        String groundHeads = System.getProperty("probmat.groundHeads");
        System.setProperty("probmat.groundHeads", "rete");
        try {
            LineageRecorder rec = new LineageRecorder(scope);
            TransitiveMaterializer tm = new TransitiveMaterializer(rules, data, rec);
            tm.run();
            rec.freeze();
            Graph g = tm.materialization();
            return new Run(new HashSet<>(g.find().toList()), g, rec, tm);
        } finally {
            if (groundHeads == null) {
                System.clearProperty("probmat.groundHeads");
            } else {
                System.setProperty("probmat.groundHeads", groundHeads);
            }
            if (before == null) {
                System.clearProperty("probmat.classHierarchy");
            } else {
                System.setProperty("probmat.classHierarchy", before);
            }
        }
    }

    static Set<Triple> stock(List<Rule> rules, Graph data) {
        GenericRuleReasoner reasoner = new GenericRuleReasoner(rules);
        reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
        InfGraph inf = reasoner.bind(data);
        inf.prepare();
        return new HashSet<>(inf.find().toList());
    }

    /** The recorded firings in the order of the log, as head, rule name and body triples. */
    static List<String> log(LineageRecorder rec) {
        DerivationLog log = rec.log();
        List<int[]> byPosition = new ArrayList<>();
        for (int h = 0; h < rec.dictionary().size(); h++) {
            for (int k = 0; k < log.derivationCount(h); k++) {
                byPosition.add(new int[] {log.derivation(h, k), h});
            }
        }
        byPosition.sort((a, b) -> Integer.compare(a[0], b[0]));
        List<String> out = new ArrayList<>();
        for (int[] ph : byPosition) {
            int pos = ph[0];
            StringBuilder sb = new StringBuilder().append(pos).append(' ').append(ph[1]).append(' ')
                    .append(rec.rule(log.ruleAt(pos)).getName());
            for (int i = 0; i < log.bodyLengthAt(pos); i++) {
                sb.append(' ').append(log.bodyAt(pos, i));
            }
            out.add(sb.toString());
        }
        return out;
    }

    static List<Triple> dictionary(LineageRecorder rec) {
        List<Triple> out = new ArrayList<>();
        for (int i = 0; i < rec.dictionary().size(); i++) {
            out.add(rec.dictionary().triple(i));
        }
        return out;
    }

    /** find, contains and size of the graph against the set, for the patterns of the class view. */
    static void assertAnswersAsTheSet(Graph g, Set<Triple> all, String what) {
        assertEquals(all.size(), g.size(), what + ": size");
        Set<Node> subjects = all.stream().map(Triple::getSubject).collect(Collectors.toSet());
        Set<Node> objects = all.stream().filter(t -> t.getPredicate().equals(T)).map(Triple::getObject)
                .collect(Collectors.toSet());
        for (Node s : subjects) {
            Set<Triple> want = all.stream().filter(t -> t.getSubject().equals(s) && t.getPredicate().equals(T))
                    .collect(Collectors.toSet());
            List<Triple> got = g.find(s, T, Node.ANY).toList();
            assertEquals(want, new HashSet<>(got), what + ": find(" + s + ", type, ANY)");
            assertEquals(want.size(), got.size(), what + ": no duplicates");
            assertEquals(all.stream().filter(t -> t.getSubject().equals(s)).collect(Collectors.toSet()),
                    new HashSet<>(g.find(s, Node.ANY, Node.ANY).toList()), what + ": find(" + s + ", ANY, ANY)");
        }
        for (Node o : objects) {
            Set<Triple> want = all.stream().filter(t -> t.getObject().equals(o) && t.getPredicate().equals(T))
                    .collect(Collectors.toSet());
            List<Triple> got = g.find(Node.ANY, T, o).toList();
            assertEquals(want, new HashSet<>(got), what + ": find(ANY, type, " + o + ")");
            assertEquals(want.size(), got.size());
            for (Node s : subjects) {
                assertEquals(all.contains(Triple.create(s, T, o)), g.contains(s, T, o));
            }
        }
        assertEquals(all.size(), g.find().toList().size(), what + ": find() without duplicates");
    }

    @Test
    public void theModuleChangesNeitherTheMaterializationNorTheRecording() {
        Random rnd = new Random(17);
        int leftOut = 0;
        int viewTriples = 0;
        int recorded = 0;
        for (int round = 0; round < 150; round++) {
            int classes = 4 + rnd.nextInt(30);
            int properties = 1 + rnd.nextInt(4);
            List<Rule> rules = Rule.parseRules(rules(rnd, classes, properties, rnd.nextInt(5)));
            Graph data = data(rnd, 5 + rnd.nextInt(25), classes, properties);
            List<Node> scopeClasses = new ArrayList<>();
            for (int k = 0; k < classes; k++) {
                if (rnd.nextInt(4) == 0) {
                    scopeClasses.add(node("C" + k));
                }
            }
            List<Node> scopeProperties = new ArrayList<>(List.of(node("_bot")));
            if (rnd.nextBoolean()) {
                scopeProperties.add(node("P" + rnd.nextInt(properties)));
            }
            boolean everything = round % 10 == 0;
            LineageScope scope = everything ? LineageScope.all() : LineageScope.of(scopeClasses, scopeProperties);
            Run off = run(rules, data, scope, false);
            Run on = run(rules, data, scope, true);
            String what = "round " + round;
            assertEquals(stock(rules, data), off.materialization(), what + ": without the module as stock RETE");
            assertEquals(off.materialization(), on.materialization(), what + ": materialization");
            assertEquals(dictionary(off.recorder()), dictionary(on.recorder()), what + ": dictionary");
            assertEquals(log(off.recorder()), log(on.recorder()), what + ": derivations");
            assertAnswersAsTheSet(on.graph(), on.materialization(), what);
            leftOut += on.tm().profile().getOrDefault("class_rules_left_out", 0.0).intValue();
            viewTriples += on.tm().profile().getOrDefault("class_view_triples", 0.0).intValue();
            recorded += on.recorder().log().firingCount();
            if (everything) {
                assertEquals(0.0, on.tm().profile().get("class_rules_left_out"), "everything is recorded");
            }
        }
        assertTrue(leftOut > 500, "rules left out: " + leftOut);
        assertTrue(viewTriples > 500, "triples in the view: " + viewTriples);
        assertTrue(recorded > 2000, "recorded firings: " + recorded);
    }

    @Test
    public void classRulesAreRecognisedExactly() {
        List<Rule> rules = Rule.parseRules(
                "[a: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ")]\n"
                + "[b: (?x " + TYPE + " " + c(1) + ") -> (?y " + TYPE + " " + c(2) + ")]\n"
                + "[c: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " ?k)]\n"
                + "[d: (<" + EX + "i> " + TYPE + " " + c(1) + ") -> (<" + EX + "i> " + TYPE + " " + c(2) + ")]\n"
                + "[e: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ") (?x " + TYPE + " " + c(3) + ")]\n"
                + "[f: (?x " + TYPE + " " + c(1) + ") notEqual(?x, ?x) -> (?x " + TYPE + " " + c(2) + ")]\n"
                + "[g: (?x " + p(1) + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ")]\n");
        assertNotNull(ClassHierarchy.classRule(rules.get(0)));
        for (int i = 1; i < rules.size(); i++) {
            assertNull(ClassHierarchy.classRule(rules.get(i)), rules.get(i).getName());
        }
    }

    @Test
    public void aRuleThatReadsEveryClassKeepsTheWholeHierarchyInRete() {
        String hierarchy = "[a: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ")]\n";
        for (String reader : List.of("[r: (?x " + TYPE + " ?k) -> (?x " + p(1) + " ?x)]\n",
                "[r: (?x ?q " + c(2) + ") -> (?x " + p(1) + " ?x)]\n",
                "[r: (?x " + p(1) + " ?y) noValue(?x " + TYPE + " " + c(2) + ") -> (?x " + p(2) + " ?y)]\n")) {
            ClassHierarchy h = ClassHierarchy.of(Rule.parseRules(hierarchy + reader), null, List.of());
            assertNotNull(h.allNeededBecause(), reader);
            assertTrue(h.leftOut().isEmpty(), reader);
        }
        ClassHierarchy h = ClassHierarchy.of(Rule.parseRules(hierarchy), null, List.of());
        assertNull(h.allNeededBecause());
        assertEquals(1, h.leftOut().size());
        ClassHierarchy observed = ClassHierarchy.of(Rule.parseRules(hierarchy), null, List.of(RDF.type.asNode()));
        assertTrue(observed.leftOut().isEmpty(), "a transitive rdf:type leaves the hierarchy alone");
    }

    @Test
    public void aClassBelowAnObservedClassStaysInRete() {
        List<Rule> rules = Rule.parseRules(
                "[a: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(2) + ")]\n"
                + "[b: (?x " + TYPE + " " + c(2) + ") -> (?x " + TYPE + " " + c(3) + ")]\n"
                + "[c: (?x " + TYPE + " " + c(3) + ") -> (?x " + TYPE + " " + c(4) + ")]\n"
                + "[d: (?x " + TYPE + " " + c(1) + ") -> (?x " + TYPE + " " + c(5) + ")]\n");
        LineageRecorder rec = new LineageRecorder(LineageScope.of(List.of(node("C3")), List.of()));
        ClassHierarchy h = ClassHierarchy.of(rules, rec, List.of());
        assertEquals(Set.of("c", "d"), h.leftOut().stream().map(Rule::getName).collect(Collectors.toSet()),
                "C1 and C2 lead to the observed C3; C4 and C5 lead nowhere");
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(Triple.create(node("x"), T, node("C1")));
        TransitiveMaterializer tm = new TransitiveMaterializer(rules, data, rec);
        tm.run();
        rec.freeze();
        assertTrue(tm.graph().contains(node("x"), T, node("C3")), "RETE derives the observed class");
        assertFalse(tm.graph().contains(node("x"), T, node("C4")), "the dead classes stay out of RETE");
        assertTrue(tm.materialization().contains(node("x"), T, node("C4")));
        assertTrue(tm.materialization().contains(node("x"), T, node("C5")));
        assertEquals(5, tm.materialization().size());
        assertEquals(1, rec.log().firingCount(), "only the firing into C3 is recorded");
        assertEquals(1, rec.log().derivationCount(rec.dictionary().lookup(Triple.create(node("x"), T, node("C3")))));
    }
}
