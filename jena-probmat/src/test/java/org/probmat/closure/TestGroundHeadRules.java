package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.stream.Collectors;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.probmat.lineage.DerivationLog;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;

/**
 * The rules with a ground head that no rule reads, matched after the fixpoint, against the same rules in RETE
 * (-Dprobmat.groundHeads=rete): on the random rule sets of {@link TestClassHierarchy} with more bottom rules, the
 * materialization is the same set of triples and the recorder holds the same firings, each as often.
 */
public class TestGroundHeadRules {
    static final String BOT = "(<" + TestClassHierarchy.EX + "_bot> <" + TestClassHierarchy.EX + "_bot> <"
            + TestClassHierarchy.EX + "_bot>)";

    static String bottomRules(Random rnd, int classes, int properties, int count) {
        StringBuilder sb = new StringBuilder();
        for (int k = 0; k < count; k++) {
            String p = TestClassHierarchy.p(rnd.nextInt(properties));
            String q = TestClassHierarchy.p(rnd.nextInt(properties));
            String c = "(?x " + TestClassHierarchy.TYPE + " " + TestClassHierarchy.c(rnd.nextInt(classes)) + ")";
            sb.append("[n").append(k).append(": ");
            switch (rnd.nextInt(5)) {
                case 0 -> sb.append("(?x ").append(p).append(" ?y) (?x ").append(q).append(" ?y)");
                case 1 -> sb.append("(?x ").append(p).append(" ?x)");
                case 2 -> sb.append("(?x ").append(p).append(" ?y) (?y ").append(q).append(" ?z) ").append(c);
                case 3 -> sb.append(c).append(" (?y ").append(p).append(" ?x)");
                default -> sb.append(c);
            }
            sb.append(" -> ").append(BOT).append("]\n");
        }
        return sb.toString();
    }

    static TestClassHierarchy.Run run(List<Rule> rules, Graph data, LineageScope scope, boolean deferred) {
        String before = System.getProperty("probmat.groundHeads");
        if (!deferred) {
            System.setProperty("probmat.groundHeads", "rete");
        }
        try {
            LineageRecorder rec = new LineageRecorder(scope);
            TransitiveMaterializer tm = new TransitiveMaterializer(rules, data, rec);
            tm.run();
            rec.freeze();
            Graph g = tm.materialization();
            return new TestClassHierarchy.Run(new HashSet<>(g.find().toList()), g, rec, tm);
        } finally {
            if (before == null) {
                System.clearProperty("probmat.groundHeads");
            } else {
                System.setProperty("probmat.groundHeads", before);
            }
        }
    }

    /** The recorded firings as head, rule name and body triples, sorted. */
    static List<String> firings(LineageRecorder rec) {
        DerivationLog log = rec.log();
        List<String> out = new ArrayList<>();
        for (int h = 0; h < rec.dictionary().size(); h++) {
            for (int k = 0; k < log.derivationCount(h); k++) {
                int pos = log.derivation(h, k);
                StringBuilder sb = new StringBuilder().append(rec.dictionary().triple(h)).append(' ')
                        .append(rec.rule(log.ruleAt(pos)).getName());
                for (int i = 0; i < log.bodyLengthAt(pos); i++) {
                    sb.append(' ').append(rec.dictionary().triple(log.bodyAt(pos, i)));
                }
                out.add(sb.toString());
            }
        }
        Collections.sort(out);
        return out;
    }

    @Test
    public void matchingAfterTheFixpointChangesNeitherTheMaterializationNorTheFirings() {
        Random rnd = new Random(23);
        int deferred = 0;
        long bottomFirings = 0;
        int inconsistent = 0;
        for (int round = 0; round < 200; round++) {
            int classes = 4 + rnd.nextInt(20);
            int properties = 1 + rnd.nextInt(4);
            List<Rule> rules = Rule.parseRules(TestClassHierarchy.rules(rnd, classes, properties, rnd.nextInt(5))
                    + bottomRules(rnd, classes, properties, rnd.nextInt(8)));
            Graph data = TestClassHierarchy.data(rnd, 5 + rnd.nextInt(25), classes, properties);
            LineageScope scope = round % 3 == 0 ? LineageScope.all()
                    : LineageScope.of(List.of(TestClassHierarchy.node("C" + rnd.nextInt(classes))),
                            List.of(TestClassHierarchy.node("_bot")));
            TestClassHierarchy.Run rete = run(rules, data, scope, false);
            TestClassHierarchy.Run on = run(rules, data, scope, true);
            String what = "round " + round;
            assertEquals(TestClassHierarchy.stock(rules, data), rete.materialization(), what + ": in RETE as stock RETE");
            assertEquals(rete.materialization(), on.materialization(), what + ": materialization");
            assertEquals(firings(rete.recorder()), firings(on.recorder()), what + ": firings");
            assertEquals(rete.recorder().observedFirings(), on.recorder().observedFirings(), what + ": observed firings");
            assertEquals(0.0, rete.tm().profile().get("ground_head_rules"), what);
            deferred += on.tm().profile().get("ground_head_rules").intValue();
            bottomFirings += on.tm().profile().get("ground_head_firings").longValue();
            inconsistent += on.materialization().stream().anyMatch(t -> t.getPredicate().getURI().endsWith("_bot")) ? 1 : 0;
        }
        assertTrue(deferred > 500, "rules matched after the fixpoint: " + deferred);
        assertTrue(bottomFirings > 2000, "their firings: " + bottomFirings);
        assertTrue(inconsistent > 50 && inconsistent < 200, "rounds with bottom: " + inconsistent);
    }

    static Set<String> names(String rules) {
        List<Rule> parsed = Rule.parseRules(rules);
        return TransitiveMaterializer.groundHeadRules(parsed, parsed).stream().map(Rule::getName).collect(Collectors.toSet());
    }

    @Test
    public void onlyGroundHeadsThatNoRuleReadsAreRecognised() {
        String a = "(?x <http://ex.org/o#p> ?y)";
        assertEquals(Set.of("b"), names("[b: " + a + " -> " + BOT + "]"));
        assertEquals(Set.of(), names("[v: " + a + " -> (?y <http://ex.org/o#p> ?x)]"), "a head with variables");
        assertEquals(Set.of(), names("[b: " + a + " notEqual(?x, ?y) -> " + BOT + "]"), "a builtin in the body");
        assertEquals(Set.of(), names("[b: " + a + " -> " + BOT + "]\n[r: " + BOT + " " + a + " -> (?x <http://ex.org/o#q> ?y)]"),
                "a rule reads the head");
        assertEquals(Set.of(), names("[b: " + a + " -> " + BOT + "]\n[r: (?s ?p ?o) -> (?o ?p ?s)]"),
                "a rule reads every triple");
        assertEquals(Set.of("b"), names("[b: " + a + " -> " + BOT + "]\n[r: (?s <http://ex.org/o#q> ?o) -> (?o <http://ex.org/o#p> ?s)]"));
    }

    /** RETE matches a constant of a pattern by value and joins on equal terms: 1 and 01 as xsd:integer do not join. */
    @Test
    public void literalsMatchAsInRete() {
        List<Rule> rules = Rule.parseRules("[b: (?x <http://ex.org/o#p> ?v) (?y <http://ex.org/o#q> ?v) -> " + BOT + "]\n"
                + "[c: (?x <http://ex.org/o#p> 1) -> " + BOT + "]");
        Graph data = GraphMemFactory.createDefaultGraph();
        data.add(Triple.create(TestClassHierarchy.node("a"), TestClassHierarchy.node("p"),
                NodeFactory.createLiteralDT("01", XSDDatatype.XSDinteger)));
        data.add(Triple.create(TestClassHierarchy.node("b"), TestClassHierarchy.node("q"),
                NodeFactory.createLiteralDT("1", XSDDatatype.XSDinteger)));
        TestClassHierarchy.Run rete = run(rules, data, LineageScope.all(), false);
        TestClassHierarchy.Run on = run(rules, data, LineageScope.all(), true);
        assertEquals(2.0, on.tm().profile().get("ground_head_rules"));
        assertEquals(rete.materialization(), on.materialization());
        assertEquals(firings(rete.recorder()), firings(on.recorder()));
        assertEquals(1, on.recorder().log().firingCount());
        data.add(Triple.create(TestClassHierarchy.node("b"), TestClassHierarchy.node("q"),
                NodeFactory.createLiteralDT("01", XSDDatatype.XSDinteger)));
        assertEquals(firings(run(rules, data, LineageScope.all(), false).recorder()),
                firings(run(rules, data, LineageScope.all(), true).recorder()));
        assertEquals(2, run(rules, data, LineageScope.all(), true).recorder().log().firingCount());
    }
}
