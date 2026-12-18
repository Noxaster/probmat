package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.RuleModel.*;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import org.junit.jupiter.api.Test;

public class TestBottomAnalysis {
    private static final BottomAnalysis.Limits SHORT = new BottomAnalysis.Limits(3, 12, 1_000, 100_000, 1_000_000);

    @Test public void subclassStarsDoNotConsumeTheExplicitUnfoldingBudget() {
        List<RuleSpec> rules = new ArrayList<>();
        for (int i = 0; i < 150; i++) {
            rules.add(rule(new Atom("A"), new Atom("A" + i)));
            rules.add(rule(new Atom("B"), new Atom("B" + i)));
        }
        rules.add(bottom(new Atom("A"), new Atom("B")));
        var result = analyze(rules, new BottomAnalysis.Limits(1, 2, 1, 0, 0));
        assertNull(result.note());
        assertEquals(1, result.groups().size());
        assertEquals(302, relations(result.groups().get(0)).size());
        assertEquals(true, result.groups().get(0).get("safe"));
        assertFalse(result.groups().get(0).containsKey("coarse"));
    }

    @Test public void signedStarsKeepBothArgumentDirections() {
        var result = analyze(List.of(rule(new Atom("A"), new Atom("R", "x", "y")),
                rule(new Atom("B", "y"), new Atom("R", "x", "y")),
                bottom(new Atom("A"), new Atom("B"))), SHORT);
        assertNull(result.note());
        assertEquals(Set.of("A", "B", "R"), relations(result.groups().get(0)));
        assertEquals(false, result.groups().get(0).get("safe"));
    }

    @Test public void killedRelationsStillExpandTheirConjunctiveSources() {
        List<RuleSpec> rules = List.of(rule(new Atom("A"), new Atom("C")), rule(new Atom("B"), new Atom("C")),
                rule(new Atom("C"), new Atom("D"), new Atom("E")), bottom(new Atom("A"), new Atom("B")));
        var result = analyze(rules, SHORT);
        assertNull(result.note());
        assertEquals(Set.of("C"), result.killed());
        assertEquals(Set.of(Set.of("A", "B"), Set.of("C"), Set.of("D", "E")),
                new java.util.HashSet<>(result.groups().stream().map(TestBottomAnalysis::relations).toList()));
        QueryRewriter rewriter = new QueryRewriter(ontology(rules).rules());
        assertTrue(rewriter.entailsBottom(cq(List.of(new Atom("D", "?x"), new Atom("E", "?x")))));
        assertFalse(rewriter.entailsBottom(cq(List.of(new Atom("D", "?x"), new Atom("E", "?y")))));
    }

    @Test public void aCappedRuleDoesNotCoarsenAnIndependentStar() {
        var result = analyze(List.of(rule(new Atom("R", "x", "z"), new Atom("R", "x", "y"), new Atom("R", "y", "z")),
                bottom(new Atom("A"), new Atom("R", "x", "y"), new Atom("B", "y")),
                bottom(new Atom("C"), new Atom("D"))), SHORT);
        assertNotNull(result.note());
        assertEquals(2, result.groups().size());
        var independent = result.groups().stream().filter(g -> relations(g).equals(Set.of("C", "D"))).findFirst().orElseThrow();
        assertEquals(true, independent.get("safe"));
        assertFalse(independent.containsKey("coarse"));
        var capped = result.groups().stream().filter(g -> relations(g).contains("R")).findFirst().orElseThrow();
        assertEquals(true, capped.get("coarse"));
        assertEquals(false, capped.get("safe"));
    }

    @Test public void aLaterBottomRuleLetsAnEarlierCappedRuleFinish() {
        RuleSpec recursive = rule(new Atom("R", "x", "z"), new Atom("R", "x", "y"), new Atom("S", "y", "z"));
        RuleSpec first = bottom(new Atom("A"), new Atom("R", "x", "y"), new Atom("B", "y"));
        var without = analyze(List.of(recursive, first), SHORT);
        assertNotNull(without.note());
        RuleSpec later = bottom(new Atom("A"), new Atom("R", "x", "y"));
        var result = analyze(List.of(recursive, first, later), SHORT);
        assertNull(result.note());
        assertEquals(1, result.groups().size());
        assertEquals(Set.of("A", "R"), relations(result.groups().get(0)));
        assertEquals(true, result.groups().get(0).get("safe"));
        assertEquals(List.of(1, 2), result.groups().get(0).get("bot_rules"));
    }

    @Test public void fixedConstantsKeepTheConservativeScope() {
        var result = analyze(List.of(rule(new Atom("A"), new Atom("R", "x", "#http://example.org/fixed")),
                bottom(new Atom("A"), new Atom("B"))), SHORT);
        assertFalse(result.chaseAvailable());
        assertTrue(result.killed().isEmpty());
        assertEquals(Set.of("A", "B", "R"), relations(result.groups().get(0)));
        assertEquals(true, result.groups().get(0).get("coarse"));
    }

    private static BottomAnalysis.Result analyze(List<RuleSpec> rules, BottomAnalysis.Limits limits) {
        Ontology ontology = ontology(rules);
        return BottomAnalysis.analyze(ontology, new QueryRewriter(ontology.rules()), new HashMap<>(), limits);
    }

    private static Ontology ontology(List<RuleSpec> rules) {
        Map<String, Integer> arities = new TreeMap<>();
        for (RuleSpec rule : rules) {
            List<Atom> atoms = new ArrayList<>(rule.body()); atoms.add(rule.head());
            for (Atom atom : atoms) if (!atom.relation().equals(BOT)) arities.put(atom.relation(), atom.terms().size());
        }
        return new Ontology("http://ex.org/o#", rules, arities);
    }

    private static RuleSpec rule(Atom head, Atom... body) {
        return new RuleSpec(java.util.Arrays.stream(body).map(TestBottomAnalysis::unary).toList(), unary(head));
    }

    private static RuleSpec bottom(Atom... body) {
        return new RuleSpec(java.util.Arrays.stream(body).map(TestBottomAnalysis::unary).toList(), new Atom(BOT));
    }

    private static Atom unary(Atom atom) { return atom.terms().isEmpty() ? new Atom(atom.relation(), "x") : atom; }

    private static Set<String> relations(Map<String, Object> group) {
        Set<String> out = new TreeSet<>();
        for (Object relation : (java.util.Collection<?>)group.get("relations")) out.add((String)relation);
        return out;
    }
}
