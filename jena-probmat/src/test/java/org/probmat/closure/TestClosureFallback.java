package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.*;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestClosureFallback {
    static final String NS = "http://ex.org/o#";
    @TempDir Path root;

    static Node node(String name) { return NodeFactory.createURI(NS + name); }
    static Triple triple(String s, String p, String o) { return Triple.create(node(s), node(p), node(o)); }
    static String pattern(String p, String s, String o) { return "(" + s + " <" + NS + p + "> " + o + ")"; }
    static String trans(String p) { return "[trans" + p + ": " + pattern(p, "?x", "?y") + " "
            + pattern(p, "?y", "?z") + " -> " + pattern(p, "?x", "?z") + "]\n"; }
    static String sub(String p, String q) { return "[sub" + p + q + ": " + pattern(p, "?x", "?y")
            + " -> " + pattern(q, "?x", "?y") + "]\n"; }
    static String join(String p, String q, String r) { return "[join" + p + q + r + ": " + pattern(p, "?x", "?y")
            + " " + pattern(q, "?y", "?z") + " -> " + pattern(r, "?x", "?z") + "]\n"; }

    PlanSet plans(Set<String> transitive, int bottomRule) throws Exception {
        List<String> names = List.of("P", "Q", "R", "T", "C");
        List<String> relations = new ArrayList<>();
        for (String name : names) {
            boolean closure = transitive.contains(name);
            relations.add("\"" + name + "\":{\"arity\":2,\"level\":\"L2\",\"plan\":\""
                    + (closure ? "closure" : "lineage") + "\",\"transitive\":" + closure
                    + ",\"symmetric\":false,\"touched_groups\":" + (bottomRule < 0 ? "[]" : "[\"G\"]") + "}");
        }
        String scope = "[\"P\",\"Q\",\"R\",\"T\",\"C\"]";
        String groups = bottomRule < 0 ? "[]" : "[{\"id\":\"G\",\"relations\":" + scope
                + ",\"safe\":false,\"bot_rules\":[" + bottomRule + "]}]";
        Files.writeString(root.resolve("plans.json"), "{\"namespace\":\"" + NS + "\",\"groups\":" + groups
                + ",\"record\":" + scope + ",\"record_plans\":" + scope + ",\"relations\":{" + String.join(",", relations) + "}}");
        return PlanSet.read(root);
    }

    static AnnotatedGraph annotated(Map<Triple, Double> facts, String form) {
        Graph graph = GraphMemFactory.createDefaultGraph();
        int id = 0;
        for (var fact : facts.entrySet()) {
            graph.add(fact.getKey());
            Node term = NodeFactory.createTripleTerm(fact.getKey());
            Node probability = NodeFactory.createLiteralDT(fact.getValue().toString(), XSDDatatype.XSDdecimal);
            if (!form.equals("A")) graph.add(Triple.create(term, AnnotatedGraph.PROB, probability));
            if (!form.equals("B")) for (int k = 0; k < (form.equals("mixed") ? 2 : 1); k++) {
                Node reifier = node("reifier" + id++);
                graph.add(Triple.create(reifier, NodeFactory.createURI("http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies"), term));
                graph.add(Triple.create(reifier, AnnotatedGraph.PROB, probability));
            }
        }
        return AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
    }

    void verify(String text, Set<String> transitive, Map<Triple, Double> facts, Triple target, double expected,
            boolean conflict) throws Exception {
        List<Rule> rules = Rule.parseRules(text);
        PlanSet plans = plans(transitive, conflict ? rules.size() - 1 : -1);
        Triple bottom = triple("_bot", "_bot", "_bot");
        List<Triple> variables = new ArrayList<>(facts.keySet());
        Map<Triple, Double> probabilities = new HashMap<>();
        Map<Triple, Double> consistent = new HashMap<>();
        Set<Triple> possible = new HashSet<>();
        double consistency = 0;
        for (int mask = 0; mask < (1 << variables.size()); mask++) {
            Graph world = GraphMemFactory.createDefaultGraph();
            double weight = 1;
            for (int i = 0; i < variables.size(); i++) {
                boolean present = (mask & (1 << i)) != 0;
                double p = facts.get(variables.get(i));
                weight *= present ? p : 1 - p;
                if (present) world.add(variables.get(i));
            }
            var reasoner = new GenericRuleReasoner(rules);
            reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
            var inf = reasoner.bind(world);
            inf.prepare();
            boolean valid = !inf.contains(bottom);
            if (valid) consistency += weight;
            for (Triple f : inf.find().toList()) {
                possible.add(f);
                probabilities.merge(f, weight, Double::sum);
                if (valid) consistent.merge(f, weight, Double::sum);
            }
            inf.close();
        }
        assertEquals(expected, probabilities.get(target), 1e-12);
        for (String form : List.of("A", "B", "mixed")) {
            ProbMatEngine engine = new ProbMatEngine(plans, annotated(facts, form), rules);
            assertEquals(possible, engine.materialization(), form);
            assertEquals(1.0, engine.closureProfile().get("recorded_closure_fallback"));
            assertTrue(engine.closureReliability(target).isEmpty());
            for (Triple fact : possible) {
                if (fact.equals(bottom)) continue;
                assertEquals(probabilities.get(fact), engine.probability(fact), 1e-12, form + ": " + fact);
                assertEquals(probabilities.get(fact), engine.estimate(fact).lower(), 1e-12);
                assertEquals(consistent.getOrDefault(fact, 0.0) / consistency,
                        engine.conditionalProbability(fact).orElseThrow(), 1e-12, form + ": conditional " + fact);
            }
        }
    }

    @Test
    void recursiveEdgesKeepAllTheirProofs() throws Exception {
        verify(trans("P") + join("P", "Q", "P"), Set.of("P"),
                Map.of(triple("a", "P", "b"), .5, triple("b", "Q", "c"), .5), triple("a", "P", "c"), .25, false);
        verify(trans("P") + join("P", "Q", "P"), Set.of("P"),
                Map.of(triple("a", "P", "b"), .5, triple("b", "Q", "c"), .5, triple("a", "P", "c"), .2),
                triple("a", "P", "c"), .4, false);
    }

    @Test
    void closureDependenciesIncludeIntermediateRelationsAndCycles() throws Exception {
        verify(trans("P") + join("P", "Q", "R") + sub("R", "P"), Set.of("P"),
                Map.of(triple("a", "P", "b"), .5, triple("b", "Q", "c"), .5), triple("a", "P", "c"), .25, false);
        verify(trans("P") + trans("Q") + sub("Q", "P") + sub("P", "Q"), Set.of("P", "Q"),
                Map.of(triple("a", "Q", "b"), .5, triple("b", "Q", "c"), .5), triple("a", "P", "c"), .25, false);
    }

    @Test
    void closureOutputsCanFeedOtherClosures() throws Exception {
        verify(trans("P") + trans("Q") + sub("Q", "P"), Set.of("P", "Q"),
                Map.of(triple("a", "Q", "b"), .5, triple("b", "Q", "c"), .5), triple("a", "P", "c"), .25, false);
        verify(trans("P") + trans("Q") + join("Q", "T", "P"), Set.of("P", "Q"),
                Map.of(triple("a", "Q", "b"), .5, triple("b", "Q", "c"), .5, triple("c", "T", "d"), .5),
                triple("a", "P", "d"), .125, false);
    }

    @Test
    void fallbackPreservesConditioning() throws Exception {
        String conflict = "[bot: " + pattern("P", "?x", "?y") + " " + pattern("C", "?x", "?y")
                + " -> " + pattern("_bot", "<" + NS + "_bot>", "<" + NS + "_bot>") + "]";
        verify(trans("P") + join("P", "Q", "P") + conflict, Set.of("P"),
                Map.of(triple("a", "P", "b"), .5, triple("b", "Q", "c"), .5, triple("a", "C", "c"), .5),
                triple("a", "P", "c"), .25, true);
    }

    @Test
    void ordinaryClosureStillUsesTheGraphAlgorithm() throws Exception {
        List<Rule> rules = Rule.parseRules(trans("P") + sub("Q", "P"));
        assertFalse(TransitiveMaterializer.requiresRecordedLineage(rules));
        var engine = new ProbMatEngine(plans(Set.of("P"), -1), annotated(Map.of(
                triple("a", "Q", "b"), .5, triple("b", "P", "c"), .5), "mixed"), rules);
        assertEquals(.25, engine.probability(triple("a", "P", "c")));
        assertTrue(engine.closureReliability(triple("a", "P", "c")).isPresent());
        assertEquals(0.0, engine.closureProfile().get("recorded_closure_fallback"));
    }

    @Test
    void builtinsInRuleBodiesDoNotForceRecordedLineage() throws Exception {
        String conflict = "[bot: " + pattern("Q", "?x", "?a") + " " + pattern("Q", "?x", "?b") + " notEqual(?a, ?b)"
                + " -> " + pattern("_bot", "<" + NS + "_bot>", "<" + NS + "_bot>") + "]";
        List<Rule> rules = Rule.parseRules(trans("P") + sub("Q", "P") + conflict);
        assertFalse(TransitiveMaterializer.requiresRecordedLineage(rules));
        assertTrue(TransitiveMaterializer.requiresRecordedLineage(
                Rule.parseRules(trans("P") + "[any: (?x ?p ?y) -> (?y ?p ?x)]")));
        Map<Triple, Double> facts = Map.of(triple("a", "Q", "b"), .5, triple("b", "P", "c"), .5, triple("a", "Q", "d"), .5);
        for (String form : List.of("A", "B", "mixed")) {
            var engine = new ProbMatEngine(plans(Set.of("P"), rules.size() - 1), annotated(facts, form), rules);
            assertEquals(0.0, engine.closureProfile().get("recorded_closure_fallback"), form);
            assertTrue(engine.closureReliability(triple("a", "P", "c")).isPresent(), form);
            assertEquals(.25, engine.probability(triple("a", "P", "c")), 1e-12, form);
            // bottom holds when a has both Q values; Pr(a P c and consistent) = .5 * .5 * .5 over Pr(consistent) = .75
            assertEquals(.125 / .75, engine.conditionalProbability(triple("a", "P", "c")).orElseThrow(), 1e-12, form);
        }
    }

    static final String SAME = "<http://www.w3.org/2002/07/owl#sameAs>";
    static final String EQUALITY = "[eqs: (?s ?p ?o) (?s " + SAME + " ?t) notEqual(?s, ?t) -> (?t ?p ?o)]\n"
            + "[eqo: (?s ?p ?o) (?o " + SAME + " ?t) notEqual(?o, ?t) -> (?s ?p ?t)]\n";

    @Test
    void equalityRulesWithoutEqualityDoNotForceRecordedLineage() throws Exception {
        List<Rule> rules = Rule.parseRules(trans("P") + sub("Q", "P") + EQUALITY);
        // structurally a rule with a variable property can derive P edges from closure pairs
        assertTrue(TransitiveMaterializer.requiresRecordedLineage(rules));
        Map<Triple, Double> facts = Map.of(triple("a", "Q", "b"), .5, triple("b", "P", "c"), .5);
        Graph withEquality = GraphMemFactory.createDefaultGraph();
        annotated(facts, "A").asserted().find().forEachRemaining(withEquality::add);
        withEquality.add(Triple.create(node("c"), NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs"), node("d")));
        assertTrue(TransitiveMaterializer.requiresRecordedLineage(rules, withEquality));
        assertFalse(TransitiveMaterializer.requiresRecordedLineage(rules, annotated(facts, "A").asserted()));
        assertEquals(2, TransitiveMaterializer.liveRules(rules, p -> !p.getURI().endsWith("sameAs")).size());
        for (String form : List.of("A", "B", "mixed")) {
            var engine = new ProbMatEngine(plans(Set.of("P"), -1), annotated(facts, form), rules);
            assertEquals(0.0, engine.closureProfile().get("recorded_closure_fallback"), form);
            assertFalse(engine.closureFilterOff(), form);
            assertTrue(engine.closureReliability(triple("a", "P", "c")).isPresent(), form);
            assertEquals(.25, engine.probability(triple("a", "P", "c")), 1e-12, form);
        }
    }

    @Test
    void derivableEqualityKeepsRecordedLineage() throws Exception {
        // F is functional, so x F c and x F d derive c sameAs d, and the equality rules then derive the edge a P d
        // from the closure pair a P c, which the closure module cannot carry: with owl:sameAs derivable the equality
        // rules are live and the lineage stays recorded.
        String functional = "[fun: " + pattern("F", "?x", "?a") + " " + pattern("F", "?x", "?b") + " notEqual(?a, ?b)"
                + " -> (?a " + SAME + " ?b)]\n";
        List<Rule> rules = Rule.parseRules(trans("P") + sub("Q", "P") + functional + EQUALITY);
        Map<Triple, Double> facts = Map.of(triple("a", "Q", "b"), .5, triple("b", "P", "c"), .5,
                triple("x", "F", "c"), .5, triple("x", "F", "d"), .5);
        assertTrue(TransitiveMaterializer.requiresRecordedLineage(rules, annotated(facts, "A").asserted()));
        assertEquals(rules.size(), TransitiveMaterializer.liveRules(rules, p -> !p.getURI().endsWith("sameAs")).size());
        for (String form : List.of("A", "B", "mixed")) {
            var engine = new ProbMatEngine(plans(Set.of("P"), -1), annotated(facts, form), rules);
            assertTrue(engine.materialization().contains(triple("a", "P", "d")), form);
            assertEquals(1.0, engine.closureProfile().get("recorded_closure_fallback"), form);
            assertEquals(.25, engine.probability(triple("a", "P", "c")), 1e-12, form);
        }
    }
}
