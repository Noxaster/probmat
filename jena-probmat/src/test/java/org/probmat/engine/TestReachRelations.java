package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.plan.PlanSet;

/** The rule shapes that make a relation a reach relation, and the shapes that do not. */
public class TestReachRelations {
    static final String NS = "http://ex.org/o#";
    @TempDir Path root;

    static String atom(String p, String s, String o) {
        return "(" + s + " <" + NS + p + "> " + o + ")";
    }

    static String rule(String name, String body, String head) {
        return "[" + name + ": " + body + " -> " + head + "]\n";
    }

    /** The rules of Wikidata's class memberships: stated_k ⊑ stated ⊑ memberOf, stated ∘ up ⊑ memberOf, up transitive. */
    static String wikidata() {
        return rule("r0", atom("stated", "?x", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r1", atom("stated", "?x", "?c") + " " + atom("up", "?c", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r2", atom("statedNone", "?x", "?y"), atom("stated", "?x", "?y"))
                + rule("r3", atom("subclassOf", "?x", "?y"), atom("up", "?x", "?y"))
                + rule("r4", atom("up", "?x", "?y") + " " + atom("up", "?y", "?z"), atom("up", "?x", "?z"));
    }

    /** plans.json with the given plan of every relation; the closure relations are transitive. */
    PlanSet plans(Map<String, String> kinds) throws Exception {
        List<String> relations = new ArrayList<>();
        for (var e : kinds.entrySet()) {
            boolean closure = e.getValue().equals("closure");
            relations.add("\"" + e.getKey() + "\":{\"arity\":2,\"level\":\"L2\",\"plan\":\"" + e.getValue()
                    + "\",\"transitive\":" + closure + ",\"symmetric\":false,\"touched_groups\":[]}");
        }
        String scope = "[\"" + String.join("\",\"", kinds.keySet()) + "\"]";
        Files.writeString(root.resolve("plans.json"), "{\"namespace\":\"" + NS + "\",\"groups\":[],\"record\":" + scope
                + ",\"record_plans\":" + scope + ",\"relations\":{" + String.join(",", relations) + "}}");
        return PlanSet.read(root);
    }

    static Map<String, String> kinds(String... pairs) {
        Map<String, String> m = new LinkedHashMap<>();
        for (int i = 0; i < pairs.length; i += 2) m.put(pairs[i], pairs[i + 1]);
        return m;
    }

    Map<String, String> wikidataKinds() {
        return kinds("memberOf", "lineage", "stated", "safe", "statedNone", "safe", "subclassOf", "safe", "up", "closure");
    }

    Map<String, ReachRelations.Shape> analyze(Map<String, String> kinds, String rules) throws Exception {
        return ReachRelations.analyze(plans(kinds), Rule.parseRules(rules));
    }

    @Test
    void wikidataMembershipsAreAReachRelation() throws Exception {
        Map<String, ReachRelations.Shape> shapes = analyze(wikidataKinds(), wikidata());
        assertEquals(Set.of("memberOf"), shapes.keySet());
        ReachRelations.Shape s = shapes.get("memberOf");
        assertEquals(NodeFactory.createURI(NS + "memberOf"), s.node());
        assertEquals(Set.of(NodeFactory.createURI(NS + "stated")), s.arcs());
        assertEquals(NodeFactory.createURI(NS + "up"), s.transitive());
    }

    @Test
    void bodyOrderAndVariableNamesDoNotMatter() throws Exception {
        String rules = rule("r0", atom("stated", "?a", "?b"), atom("memberOf", "?a", "?b"))
                + rule("r1", atom("up", "?m", "?b") + " " + atom("stated", "?a", "?m"), atom("memberOf", "?a", "?b"))
                + rule("r3", atom("subclassOf", "?x", "?y"), atom("up", "?x", "?y"))
                + rule("r4", atom("up", "?x", "?y") + " " + atom("up", "?y", "?z"), atom("up", "?x", "?z"));
        assertEquals(Set.of("memberOf"), analyze(wikidataKinds(), rules).keySet());
    }

    @Test
    void severalFirstEdgeRelations() throws Exception {
        String rules = wikidata()
                + rule("r5", atom("typed", "?x", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r6", atom("typed", "?x", "?c") + " " + atom("up", "?c", "?y"), atom("memberOf", "?x", "?y"));
        Map<String, String> kinds = wikidataKinds();
        kinds.put("typed", "safe");
        assertEquals(Set.of(NodeFactory.createURI(NS + "stated"), NodeFactory.createURI(NS + "typed")),
                analyze(kinds, rules).get("memberOf").arcs());
    }

    @Test
    void aChainWithoutItsDirectRuleIsNot() throws Exception {
        String rules = rule("r1", atom("stated", "?x", "?c") + " " + atom("up", "?c", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r4", atom("up", "?x", "?y") + " " + atom("up", "?y", "?z"), atom("up", "?x", "?z"));
        assertTrue(analyze(wikidataKinds(), rules).isEmpty());
    }

    @Test
    void aDirectRuleWithoutItsChainIsNot() throws Exception {
        String rules = wikidata() + rule("r5", atom("typed", "?x", "?y"), atom("memberOf", "?x", "?y"));
        Map<String, String> kinds = wikidataKinds();
        kinds.put("typed", "safe");
        assertTrue(analyze(kinds, rules).isEmpty());
    }

    @Test
    void anotherRuleForTheRelationIsNot() throws Exception {
        String inverse = wikidata() + rule("r5", atom("hasMember", "?y", "?x"), atom("memberOf", "?x", "?y"));
        Map<String, String> kinds = wikidataKinds();
        kinds.put("hasMember", "safe");
        assertTrue(analyze(kinds, inverse).isEmpty());
        String longer = wikidata() + rule("r5", atom("stated", "?x", "?c") + " " + atom("up", "?c", "?d") + " "
                + atom("up", "?d", "?y"), atom("memberOf", "?x", "?y"));
        assertTrue(analyze(wikidataKinds(), longer).isEmpty());
        String constant = wikidata() + rule("r5", atom("stated", "?x", "<" + NS + "Q5>"), atom("memberOf", "?x", "?x"));
        assertTrue(analyze(wikidataKinds(), constant).isEmpty());
    }

    @Test
    void theChainMustEndInAClosureRelation() throws Exception {
        Map<String, String> kinds = wikidataKinds();
        kinds.put("up", "lineage");
        assertTrue(analyze(kinds, wikidata()).isEmpty());
    }

    @Test
    void twoTransitiveRelationsAreNot() throws Exception {
        String rules = wikidata()
                + rule("r5", atom("stated", "?x", "?c") + " " + atom("partOf", "?c", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r6", atom("partOf", "?x", "?y") + " " + atom("partOf", "?y", "?z"), atom("partOf", "?x", "?z"));
        Map<String, String> kinds = wikidataKinds();
        kinds.put("partOf", "closure");
        assertTrue(analyze(kinds, rules).isEmpty());
    }

    @Test
    void edgesOrArcsThatDependOnTheRelationAreNot() throws Exception {
        String edges = wikidata() + rule("r5", atom("memberOf", "?x", "?y"), atom("subclassOf", "?x", "?y"));
        assertTrue(analyze(wikidataKinds(), edges).isEmpty());
        String arcs = wikidata() + rule("r5", atom("memberOf", "?x", "?y"), atom("statedNone", "?y", "?x"));
        assertTrue(analyze(wikidataKinds(), arcs).isEmpty());
    }

    @Test
    void variablePredicatesAndClassAtomsAreNot() throws Exception {
        String variable = wikidata() + rule("r5", "(?x ?p ?y)", "(?y ?p ?x)");
        assertTrue(analyze(wikidataKinds(), variable).isEmpty());
        String typed = wikidata().replace(atom("stated", "?x", "?y") + " -> " + atom("memberOf", "?x", "?y"),
                atom("stated", "?x", "?y") + " (?y <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <" + NS + "Class>) -> "
                        + atom("memberOf", "?x", "?y"));
        assertTrue(analyze(wikidataKinds(), typed).isEmpty());
    }

    @Test
    void theFirstEdgeMustDifferFromTheClosureRelation() throws Exception {
        String rules = rule("r0", atom("up", "?x", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r1", atom("up", "?x", "?c") + " " + atom("up", "?c", "?y"), atom("memberOf", "?x", "?y"))
                + rule("r4", atom("up", "?x", "?y") + " " + atom("up", "?y", "?z"), atom("up", "?x", "?z"));
        assertTrue(analyze(wikidataKinds(), rules).isEmpty());
    }
}
