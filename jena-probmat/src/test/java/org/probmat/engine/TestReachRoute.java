package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeMap;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;

/**
 * The reach route on Wikidata's class memberships (stated_k ⊑ stated ⊑ memberOf, stated ∘ up ⊑ memberOf, up
 * transitive, subclassOf ⊑ up), with the plans of the Java planner: small graphs with known probabilities, random
 * graphs against the enumeration of all worlds, the fallback to the lineage when the events are dependent or a core
 * is too large, and the switch -Dprobmat.reach=off. punnedType is both a type edge and a subclass edge.
 */
public class TestReachRoute {
    static final String NS = "http://ex.org/w#";
    static final String TBOX = """
            @prefix : <http://ex.org/w#> .
            @prefix owl: <http://www.w3.org/2002/07/owl#> .
            @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
            :memberOf a owl:ObjectProperty .
            :stated a owl:ObjectProperty ; rdfs:subPropertyOf :memberOf .
            :statedNone a owl:ObjectProperty ; rdfs:subPropertyOf :stated .
            :statedSource a owl:ObjectProperty ; rdfs:subPropertyOf :stated .
            :punnedType a owl:ObjectProperty ; rdfs:subPropertyOf :stated , :up .
            :subclassOf a owl:ObjectProperty ; rdfs:subPropertyOf :up .
            :up a owl:ObjectProperty , owl:TransitiveProperty .
            :memberOf owl:propertyChainAxiom ( :stated :up ) .
            """;
    static final Node MEMBER_OF = node("memberOf");

    @TempDir static Path root;
    static PlanSet plans;
    static List<Rule> rules;

    @BeforeAll
    static void plan() throws Exception {
        Path tbox = root.resolve("tbox.ttl");
        Files.writeString(tbox, TBOX);
        PlanGenerator.generate(tbox, root.resolve("plans"));
        plans = PlanSet.read(root.resolve("plans"));
        rules = Rule.parseRules(Files.readString(root.resolve("plans/rules.jena")));
    }

    static Node node(String name) {
        return NodeFactory.createURI(NS + name);
    }

    static Triple t(String s, String p, String o) {
        return Triple.create(node(s), node(p), node(o));
    }

    static AnnotatedGraph annotated(Map<Triple, Double> facts) {
        Graph graph = GraphMemFactory.createDefaultGraph();
        for (var fact : facts.entrySet()) {
            graph.add(fact.getKey());
            graph.add(Triple.create(NodeFactory.createTripleTerm(fact.getKey()), AnnotatedGraph.PROB,
                    NodeFactory.createLiteralDT(fact.getValue().toString(), XSDDatatype.XSDdecimal)));
        }
        return AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
    }

    static ProbMatEngine engine(Map<Triple, Double> facts) {
        return new ProbMatEngine(plans, annotated(facts), rules);
    }

    static ProbMatEngine engineWithoutReach(Map<Triple, Double> facts) {
        String old = System.getProperty("probmat.reach");
        System.setProperty("probmat.reach", "off");
        try {
            return engine(facts);
        } finally {
            if (old == null) System.clearProperty("probmat.reach"); else System.setProperty("probmat.reach", old);
        }
    }

    /** Pr of every memberOf fact by enumerating the worlds of the uncertain facts and materializing each with RETE. */
    static Map<Triple, Double> worlds(Map<Triple, Double> facts) {
        List<Triple> uncertain = new ArrayList<>();
        List<Triple> certain = new ArrayList<>();
        facts.forEach((f, p) -> (p == 1.0 ? certain : uncertain).add(f));
        Map<Triple, Double> out = new HashMap<>();
        for (int mask = 0; mask < (1 << uncertain.size()); mask++) {
            Graph world = GraphMemFactory.createDefaultGraph();
            certain.forEach(world::add);
            double weight = 1;
            for (int i = 0; i < uncertain.size(); i++) {
                double p = facts.get(uncertain.get(i));
                boolean present = (mask & (1 << i)) != 0;
                weight *= present ? p : 1 - p;
                if (present) world.add(uncertain.get(i));
            }
            GenericRuleReasoner reasoner = new GenericRuleReasoner(rules);
            reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
            var inf = reasoner.bind(world);
            inf.prepare();
            for (Triple f : inf.find(Node.ANY, MEMBER_OF, Node.ANY).toList()) out.merge(f, weight, Double::sum);
            inf.close();
        }
        return out;
    }

    /** The routes of the memberships, after checking each against the worlds and against the engine without the route. */
    static Map<String, Integer> verify(Map<Triple, Double> facts) {
        Map<Triple, Double> expected = worlds(facts);
        ProbMatEngine e = engine(facts);
        ProbMatEngine off = engineWithoutReach(facts);
        Set<Triple> memberships = Set.copyOf(e.graph().find(Node.ANY, MEMBER_OF, Node.ANY).toList());
        assertEquals(expected.keySet(), memberships, "the memberships of the materialization");
        Map<String, Integer> routes = new TreeMap<>();
        for (Triple f : memberships) {
            assertEquals(expected.get(f), e.probability(f), 1e-12, "Pr(" + f + ") in " + facts);
            assertEquals(expected.get(f), off.probability(f), 1e-12, "Pr(" + f + ") by its lineage in " + facts);
            assertEquals("lineage", off.route(f));
            Estimate est = e.estimate(f);
            assertTrue(est.isExact());
            assertEquals(expected.get(f), est.value(), 1e-12);
            routes.merge(e.route(f), 1, Integer::sum);
        }
        return routes;
    }

    static Map<Triple, Double> facts(Object... items) {
        Map<Triple, Double> m = new LinkedHashMap<>();
        for (int i = 0; i < items.length; i += 2) m.put((Triple) items[i], (Double) items[i + 1]);
        return m;
    }

    @Test
    void oneTypeEdgeMultipliesWithTheClassPair() {
        Map<Triple, Double> f = facts(t("e", "statedNone", "a"), .9, t("a", "subclassOf", "b"), .8,
                t("b", "subclassOf", "c"), .7, t("a", "subclassOf", "c"), .5);
        ProbMatEngine e = engine(f);
        assertEquals(.9 * (1 - (1 - .8 * .7) * (1 - .5)), e.probability(t("e", "memberOf", "c")), 1e-15);
        assertEquals(.9 * e.closureReliability(t("a", "up", "c")).getAsDouble(), e.probability(t("e", "memberOf", "c")), 1e-15);
        assertEquals("reach", e.route(t("e", "memberOf", "c")));
        assertEquals(Set.of("memberOf"), e.reachRelations().keySet());
        assertEquals("on", e.switches().get("reach"));
        assertEquals(Map.of("reach", 3), verify(f));
    }

    @Test
    void twoTypeEdgesMeetAtACutVertex() {
        Map<Triple, Double> f = facts(t("e", "statedNone", "a"), .5, t("e", "statedSource", "b"), .6,
                t("a", "subclassOf", "c"), .7, t("b", "subclassOf", "c"), .8, t("c", "subclassOf", "d"), .9);
        assertEquals((1 - (1 - .35) * (1 - .48)) * .9, engine(f).probability(t("e", "memberOf", "d")), 1e-15);
        assertEquals(Map.of("reach", 4), verify(f));
    }

    @Test
    void theSubclassEdgesOfTheEntityDoNotCount() {
        Map<Triple, Double> f = facts(t("e", "statedNone", "a"), .7, t("a", "subclassOf", "z"), .6,
                t("e", "subclassOf", "z"), .5, t("z", "subclassOf", "e"), .4);
        ProbMatEngine e = engine(f);
        assertEquals(.42, e.probability(t("e", "memberOf", "z")), 1e-15);
        assertEquals(.7 * .6 * .4, e.probability(t("e", "memberOf", "e")), 1e-15);
        verify(f);
        f.put(t("e", "statedSource", "e"), .2);
        assertEquals(1 - (1 - .42) * (1 - .2 * .5), engine(f).probability(t("e", "memberOf", "z")), 1e-15);
        verify(f);
    }

    @Test
    void anAssertedMembershipIsOneMoreAlternative() {
        Map<Triple, Double> f = facts(t("e", "memberOf", "c"), .3, t("e", "statedNone", "a"), .8,
                t("a", "subclassOf", "c"), .5, t("e", "memberOf", "b"), 1.0, t("a", "subclassOf", "b"), .6);
        ProbMatEngine e = engine(f);
        assertEquals(1 - .7 * .6, e.probability(t("e", "memberOf", "c")), 1e-15);
        assertEquals(1.0, e.probability(t("e", "memberOf", "b")));
        verify(f);
    }

    @Test
    void certainSubclassEdgesGiveTheUnionOfTheTypeEdges() {
        Map<Triple, Double> f = facts(t("a", "subclassOf", "c"), 1.0, t("b", "subclassOf", "c"), 1.0,
                t("c", "subclassOf", "d"), 1.0, t("e", "statedNone", "a"), .6, t("e", "statedSource", "b"), .5,
                t("d", "subclassOf", "g"), .5);
        ProbMatEngine e = engine(f);
        assertEquals(.8, e.probability(t("e", "memberOf", "d")), 1e-15);
        assertEquals(.4, e.probability(t("e", "memberOf", "g")), 1e-15);
        verify(f);
    }

    @Test
    void dependentEventsTakeTheLineage() {
        Map<Triple, Double> f = facts(t("e", "punnedType", "a"), .6, t("a", "subclassOf", "b"), .5,
                t("e", "statedNone", "b"), .4, t("x", "statedNone", "a"), .7);
        ProbMatEngine e = engine(f);
        assertEquals(1 - .6 * .7, e.probability(t("e", "memberOf", "b")), 1e-15);
        assertEquals("lineage", e.route(t("e", "memberOf", "b")));
        assertEquals(.35, e.probability(t("x", "memberOf", "b")), 1e-15);
        assertEquals("reach", e.route(t("x", "memberOf", "b")));
        Map<String, Integer> routes = verify(f);
        assertEquals(2, routes.get("reach"));
        assertEquals(2, routes.get("lineage"));
    }

    @Test
    void randomGraphsMatchTheWorlds() {
        Random random = new Random(20261209L);
        String[] classes = {"a", "b", "c", "d", "g"};
        String[] entities = {"x", "y", "a"};
        Map<String, Integer> total = new TreeMap<>();
        for (int k = 0; k < 40; k++) {
            Map<Triple, Double> f = new LinkedHashMap<>();
            int uncertain = 0;
            while (uncertain < 9 + random.nextInt(2)) {
                int kind = random.nextInt(10);
                Triple fact;
                if (kind < 5) {
                    fact = t(classes[random.nextInt(classes.length)], "subclassOf", classes[random.nextInt(classes.length)]);
                } else if (kind < 9) {
                    fact = t(entities[random.nextInt(entities.length)], kind < 7 ? "statedNone" : "statedSource",
                            classes[random.nextInt(classes.length)]);
                } else {
                    fact = t(entities[random.nextInt(entities.length)], k % 4 == 3 ? "punnedType" : "memberOf",
                            classes[random.nextInt(classes.length)]);
                }
                if (f.containsKey(fact)) continue;
                boolean certain = random.nextInt(8) == 0;
                f.put(fact, certain ? 1.0 : (1 + random.nextInt(9)) / 10.0);
                if (!certain) uncertain++;
            }
            verify(f).forEach((route, n) -> total.merge(route, n, Integer::sum));
        }
        System.out.println("random reach graphs, memberships by route: " + total);
        assertTrue(total.getOrDefault("reach", 0) > 100, "memberships by the reach route: " + total);
    }

    /** A directed grid of subclass edges with r rows and c columns from g0_0 to g(r-1)_(c-1), each with probability p. */
    static Map<Triple, Double> grid(int r, int c, double p) {
        Map<Triple, Double> f = new LinkedHashMap<>();
        for (int i = 0; i < r; i++) {
            for (int j = 0; j < c; j++) {
                if (j + 1 < c) f.put(t("g" + i + "_" + j, "subclassOf", "g" + i + "_" + (j + 1)), p);
                if (i + 1 < r) f.put(t("g" + i + "_" + j, "subclassOf", "g" + (i + 1) + "_" + j), p);
            }
        }
        return f;
    }

    @Test
    void aCoreBeyondTheLimitFallsBackToTheLineage() {
        Map<Triple, Double> f = grid(5, 4, .5);
        f.put(t("e", "statedNone", "g0_0"), .9);
        Triple corner = t("e", "memberOf", "g4_3");
        ProbMatEngine e = engine(f);
        assertThrows(NotComputed.class, () -> e.closureReliability(t("g0_0", "up", "g4_3")));
        double p = e.probability(corner);
        assertEquals("lineage", e.route(corner));
        assertEquals(engineWithoutReach(f).probability(corner), p, 1e-12);
        assertEquals(.9 * (1 - .75 * .75), e.probability(t("e", "memberOf", "g1_1")), 1e-15);
        assertEquals("reach", e.route(t("e", "memberOf", "g1_1")));
    }

    @Test
    void beyondTheCoresAndThePathsTheEstimateBoundsTheValue() {
        Map<Triple, Double> f = grid(8, 8, .5);
        f.put(t("e", "statedNone", "g0_0"), .9);
        Triple corner = t("e", "memberOf", "g7_7");
        ProbMatEngine e = engine(f);
        NotComputed why = assertThrows(NotComputed.class, () -> e.probability(corner));
        assertTrue(why.getMessage().startsWith("reach: "), why.getMessage());
        assertEquals("reach", e.route(corner));
        Estimate est = e.estimate(corner);
        // Monte Carlo with a fixed seed: 200,000 samples give a standard error below 0.0012. The edges go right or
        // down, so one pass over the vertices in row order finds every vertex reachable from g0_0.
        Random random = new Random(7);
        int samples = 200_000;
        int hits = 0;
        for (int s = 0; s < samples; s++) {
            boolean arc = random.nextDouble() < .9;
            boolean[] reached = new boolean[64];
            reached[0] = true;
            for (int v = 0; v < 64; v++) {
                boolean right = v % 8 < 7 && random.nextDouble() < .5;
                boolean down = v / 8 < 7 && random.nextDouble() < .5;
                if (!reached[v]) continue;
                if (right) reached[v + 1] = true;
                if (down) reached[v + 8] = true;
            }
            if (arc && reached[63]) hits++;
        }
        double mc = (double) hits / samples;
        assertTrue(est.lower() <= mc + 0.006 && mc - 0.006 <= est.upper(),
                "estimate " + est + " against Monte Carlo " + mc);
    }

    @Test
    void theSwitchTurnsTheRouteOff() {
        Map<Triple, Double> f = facts(t("e", "statedNone", "a"), .9, t("a", "subclassOf", "b"), .8);
        ProbMatEngine off = engineWithoutReach(f);
        assertEquals("off", off.switches().get("reach"));
        assertTrue(off.reachRelations().isEmpty());
        assertEquals("lineage", off.route(t("e", "memberOf", "b")));
        assertEquals(.72, off.probability(t("e", "memberOf", "b")), 1e-15);
    }
}
