package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestOwl2BenchCompatibility.*;
import static org.probmat.planner.TestTBoxCompiler.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.IntPredicate;

import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.OWL;
import org.apache.jena.vocabulary.RDF;
import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/** End-to-end compiler tests with independently specified possible-world events. */
public class TestOwlRlExecution {
    @TempDir Path temp;

    @ParameterizedTest @EnumSource(Annotation.class)
    public void functionalityAndAlternativeProofs(Annotation mode) throws Exception {
        Map<Triple, Double> facts = facts(triple("d1", "head", "alice"), .4, triple("d1", "head", "alicia"), .5,
                triple("d2", "head", "alice"), .3, triple("d2", "head", "alicia"), .6, type("alice", "Professor"), .8);
        var engine = engine(":head a owl:FunctionalProperty . :Professor a owl:Class .", facts, mode);
        verify(engine, type("alicia", "Professor"), facts, w -> (all(w, 0, 1) || all(w, 2, 3)) && all(w, 4));
        assertEquals(.2752, engine.probability(type("alicia", "Professor")), 1e-12);
        assertEquals(1, engine.consistency(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void inverseFunctionalityAndUnknownAboxPredicate(Annotation mode) throws Exception {
        var facts = facts(triple("alice", "heads", "department"), .4, triple("alicia", "heads", "department"), .5,
                triple("alice", "knows", "bob"), .8);
        var engine = engine(":heads a owl:InverseFunctionalProperty .", facts, mode);
        verify(engine, triple("alicia", "knows", "bob"), facts, w -> all(w, 0, 1, 2));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void keyNeedsClassMembershipAndSharedValue(Annotation mode) throws Exception {
        var facts = facts(type("alice", "Student"), .9, type("alicia", "Student"), .8,
                literal("alice", "id", "7"), .4, literal("alicia", "id", "07"), .5);
        var engine = engine(":Student owl:hasKey (:id) . :id a owl:DatatypeProperty .", facts, mode);
        verify(engine, same("alice", "alicia"), facts, w -> all(w, 0, 1, 2, 3));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void qualifiedMaxOneNeedsBothFillers(Annotation mode) throws Exception {
        var facts = facts(type("alice", "LeisureStudent"), .7, triple("alice", "takes", "c1"), .4,
                triple("alice", "takes", "c2"), .5, type("c1", "Course"), .8, type("c2", "Course"), .9);
        var engine = engine(":LeisureStudent rdfs:subClassOf [ owl:onProperty :takes ; owl:maxQualifiedCardinality 1 ; owl:onClass :Course ] .", facts, mode);
        verify(engine, same("c1", "c2"), facts, w -> all(w, 0, 1, 2, 3, 4));
        assertEquals(1, engine.consistency(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void allDifferentChangesConditionalProbability(Annotation mode) throws Exception {
        var facts = facts(triple("department", "head", "alice"), .4, triple("department", "head", "alicia"), .5);
        var engine = engine(":head a owl:FunctionalProperty . [] a owl:AllDifferent ; owl:distinctMembers (:alice :alicia) .", facts, mode);
        assertEquals(.8, engine.consistency(), 1e-12);
        assertEquals(.2, engine.probability(same("alice", "alicia")), 1e-12);
        assertEquals(0, engine.conditionalProbability(same("alice", "alicia")).orElseThrow(), 1e-12);
        assertEquals(.25, engine.conditionalProbability(triple("department", "head", "alice")).orElseThrow(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void fixedTboxFactsAndReflexivityAreCertain(Annotation mode) throws Exception {
        var facts = facts(type("bob", "Student"), .4);
        var engine = engine(":Student rdfs:subClassOf :Person . :alice a owl:NamedIndividual, :Student .", facts, mode);
        assertEquals(1, engine.probability(type("alice", "Person")), 1e-12);
        assertEquals(1, engine.probability(same("bob", "bob")), 1e-12);
        assertEquals(.4, engine.probability(type("bob", "Person")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void functionalDataUsesValuesAndDetectsConflicts(Annotation mode) throws Exception {
        String schema = ":age a owl:DatatypeProperty, owl:FunctionalProperty ; rdfs:range rdfs:Literal .";
        var equal = engine(schema, facts(literal("alice", "age", "21"), .4, literal("alice", "age", "021"), .5), mode);
        assertEquals(1, equal.consistency(), 1e-12);
        var different = engine(schema, facts(literal("alice", "age", "21"), .4, literal("alice", "age", "22"), .5), mode);
        assertEquals(.8, different.consistency(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void equalityReplacesObjectsAndPredicates(Annotation mode) throws Exception {
        var facts = facts(same("alice", "alicia"), .4, triple("bob", "knows", "alice"), .5,
                Triple.create(uri("knows"), OWL.sameAs.asNode(), uri("met")), .8);
        var engine = engine(":knows a owl:ObjectProperty . :marker a owl:DatatypeProperty .", facts, mode);
        verify(engine, triple("bob", "met", "alicia"), facts, w -> all(w, 0, 1, 2));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void certainCorePreservesUncertainTransitiveBridges(Annotation mode) throws Exception {
        String schema = ":partOf a owl:TransitiveProperty . :marker a owl:DatatypeProperty .";
        var facts = facts(triple("a", "partOf", "b"), 1.0, triple("b", "partOf", "c"), .5,
                triple("c", "partOf", "d"), .8);
        var optimized = engine(schema, facts, mode);
        String old = System.getProperty("probmat.certainCore");
        try {
            System.setProperty("probmat.certainCore", "false");
            var reference = engine(schema, facts, mode);
            assertTrue(reference.graph().isIsomorphicWith(optimized.graph()));
            assertEquals(.4, optimized.probability(triple("a", "partOf", "d")), 1e-12);
            assertEquals(reference.probability(triple("a", "partOf", "d")), optimized.probability(triple("a", "partOf", "d")), 1e-12);
        } finally {
            if (old == null) System.clearProperty("probmat.certainCore"); else System.setProperty("probmat.certainCore", old);
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void certainBottomMakesConditioningUndefined(Annotation mode) throws Exception {
        var facts = facts(literal("alice", "age", "21"), 1.0, literal("alice", "age", "22"), 1.0);
        var engine = engine(":age a owl:DatatypeProperty, owl:FunctionalProperty .", facts, mode);
        assertEquals(0, engine.consistency(), 1e-12);
        assertFalse(engine.consistent());
        assertTrue(engine.conditionalProbability(literal("alice", "age", "21")).isEmpty());
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void saturatedCertainClosureStillTriggersOtherRules(Annotation mode) throws Exception {
        var facts = facts(triple("a", "partOf", "b"), 1.0, triple("b", "partOf", "c"), 1.0,
                type("a", "Student"), .6);
        var engine = engine(":partOf a owl:TransitiveProperty . :marker a owl:DatatypeProperty . "
                + "[ owl:intersectionOf (:Student [ owl:onProperty :partOf ; owl:hasValue :c ]) ] rdfs:subClassOf :Member .", facts, mode);
        assertEquals(1, engine.probability(triple("a", "partOf", "c")), 1e-12);
        assertEquals(.6, engine.probability(type("a", "Member")), 1e-12);
        assertTrue(engine.timings().get("certain_core_facts") > 0);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void certainComponentsKeepAlternativeBridgeEventsSeparate(Annotation mode) throws Exception {
        var facts = facts(triple("a", "near", "b"), 1.0, triple("b", "near", "a"), 1.0,
                triple("a", "near", "c"), .4, triple("b", "near", "c"), .5, triple("c", "tail", "d"), .8);
        var engine = engine(":near a owl:TransitiveProperty . :result owl:propertyChainAxiom (:near :tail) . :marker a owl:DatatypeProperty .", facts, mode);
        assertEquals(.7, engine.probability(triple("a", "near", "c")), 1e-12);
        assertEquals(.7, engine.probability(triple("b", "near", "c")), 1e-12);
        assertEquals(.56, engine.probability(triple("a", "result", "d")), 1e-12);
    }

    private ProbMatEngine engine(String tbox, Map<Triple, Double> facts, Annotation mode) throws Exception {
        Path dir = Files.createTempDirectory(temp, "case-");
        // These cases are about recorded lineage with equality; declaring owl:Thing selects it for any TBox.
        Files.writeString(dir.resolve("tbox.ttl"), PREFIXES + "owl:Thing a owl:Class . " + tbox);
        PlanGenerator.generate(dir.resolve("tbox.ttl"), dir.resolve("plans"));
        var graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((t, p) -> annotate(graph, t, p, mode));
        var plans = PlanSet.read(dir.resolve("plans"));
        assertTrue(plans.fullLineage());
        return new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(dir.resolve("plans/rules.jena"))));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void largeClosureBlockUsesItsSmallerRecordedProof(Annotation mode) throws Exception {
        Map<Triple, Double> facts = new LinkedHashMap<>();
        for (int i = 0; i < 21; i++) for (int j = i + 1; j < 21; j++) {
            facts.put(triple("c" + i, "near", "c" + j), 1.0);
        }
        facts.put(triple("alice", "near", "c0"), .4);
        facts.put(triple("alice", "near", "c1"), .5);
        var engine = engine(":near a owl:TransitiveProperty, owl:SymmetricProperty . :marker a owl:DatatypeProperty .", facts, mode);
        Triple query = triple("alice", "near", "c2");
        assertThrows(org.probmat.prob.NotComputed.class, () -> engine.closureReliability(query));
        assertEquals(.7, engine.probability(query), 1e-12);
        assertEquals(.7, engine.conditionalProbability(query).orElseThrow(), 1e-12);
        assertEquals("closure_lineage", engine.route(query));
    }

    /** A grid of n x n individuals g{i}_{j}; neighbours are joined by an uncertain edge, so opposite corners lie in one large block. */
    private static Map<Triple, Double> grid(int n, double p) {
        Map<Triple, Double> facts = new LinkedHashMap<>();
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
            if (i + 1 < n) facts.put(triple("g" + i + "_" + j, "near", "g" + (i + 1) + "_" + j), p);
            if (j + 1 < n) facts.put(triple("g" + i + "_" + j, "near", "g" + i + "_" + (j + 1)), p);
        }
        return facts;
    }

    /** The frequency with which two individuals are connected by the edges present, over worlds drawn independently of the engine. */
    private static double connectedFrequency(Map<Triple, Double> facts, Node from, Node to, int worlds) {
        Map<Node, Integer> index = new LinkedHashMap<>();
        for (Triple t : facts.keySet()) {
            index.putIfAbsent(t.getSubject(), index.size());
            index.putIfAbsent(t.getObject(), index.size());
        }
        java.util.Random random = new java.util.Random(7);
        int[] parent = new int[index.size()];
        int hits = 0;
        for (int w = 0; w < worlds; w++) {
            for (int i = 0; i < parent.length; i++) parent[i] = i;
            for (var e : facts.entrySet()) if (random.nextDouble() < e.getValue()) {
                int a = find(parent, index.get(e.getKey().getSubject())), b = find(parent, index.get(e.getKey().getObject()));
                parent[a] = b;
            }
            if (find(parent, index.get(from)) == find(parent, index.get(to))) hits++;
        }
        return hits / (double) worlds;
    }

    private static int find(int[] parent, int x) {
        while (parent[x] != x) x = parent[x] = parent[parent[x]];
        return x;
    }

    private static double lineageQueries(ProbMatEngine engine) {
        return engine.timings().getOrDefault("requested_lineage_queries", 0.0);
    }

    private static void assertReliabilityBounds(org.probmat.prob.Estimate estimate, Map<Triple, Double> facts, Triple query) {
        assertTrue(estimate.lower() <= estimate.upper(), estimate.toString());
        // Bounds from the lineage that was not expanded would have the upper bound 1.
        assertTrue(estimate.upper() < 1, estimate.toString());
        double frequency = connectedFrequency(facts, query.getSubject(), query.getObject(), 200_000);
        assertTrue(estimate.lower() - .01 <= frequency && frequency <= estimate.upper() + .01,
                estimate + " does not contain the sampled frequency " + frequency);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void closurePairBeyondBothExactRoutesGetsTheReliabilityEstimate(Annotation mode) throws Exception {
        // Without the external counter: these tests are about the route, and its calls would use up the budget of the JVM.
        String[] names = {"probmat.lineageMaxWork", "probmat.counter"};
        String[] old = new String[names.length];
        for (int i = 0; i < names.length; i++) old[i] = System.getProperty(names[i]);
        try {
            System.setProperty("probmat.lineageMaxWork", "2000");
            System.setProperty("probmat.counter", "none");
            Map<Triple, Double> facts = grid(6, .6);
            var engine = engine(":near a owl:TransitiveProperty, owl:SymmetricProperty . :marker a owl:DatatypeProperty .", facts, mode);
            Triple query = triple("g0_0", "near", "g5_5");
            assertThrows(org.probmat.prob.NotComputed.class, () -> engine.closureReliability(query));
            assertThrows(org.probmat.prob.NotComputed.class, () -> engine.probability(query));
            assertEquals("closure_lineage", engine.route(query));
            double expanded = lineageQueries(engine);
            assertTrue(expanded > 0);
            var estimate = engine.estimate(query);
            assertEquals(expanded, lineageQueries(engine), 0, "the estimate expanded the recorded lineage again");
            assertReliabilityBounds(estimate, facts, query);
        } finally {
            for (int i = 0; i < names.length; i++) {
                if (old[i] == null) System.clearProperty(names[i]);
                else System.setProperty(names[i], old[i]);
            }
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void closurePairStoppedByTheDeadlineGetsTheReliabilityEstimate(Annotation mode) throws Exception {
        String[] names = {"probmat.lineageMaxWork", "probmat.lineageMaxBytes", "probmat.closureProofMaxWork", "probmat.recordMaxProofs",
            "probmat.counter"};
        String[] old = new String[names.length];
        for (int i = 0; i < names.length; i++) old[i] = System.getProperty(names[i]);
        try {
            // No work limit ends the expansion of the recorded lineage here; the deadline does.
            System.setProperty("probmat.lineageMaxWork", Long.toString(Long.MAX_VALUE / 4));
            System.setProperty("probmat.lineageMaxBytes", Long.toString(1L << 40));
            System.setProperty("probmat.closureProofMaxWork", Long.toString(Long.MAX_VALUE / 4));
            System.setProperty("probmat.recordMaxProofs", Integer.toString(Integer.MAX_VALUE));
            System.setProperty("probmat.counter", "none");
            Map<Triple, Double> facts = grid(6, .6);
            var engine = engine(":near a owl:TransitiveProperty, owl:SymmetricProperty . :marker a owl:DatatypeProperty .", facts, mode);
            Triple query = triple("g0_0", "near", "g5_5");
            assertThrows(org.probmat.prob.NotComputed.class, () -> engine.closureReliability(query));
            assertThrows(org.probmat.prob.EvaluationDeadline.Expired.class, () -> {
                try (var deadline = org.probmat.prob.EvaluationDeadline.after(.5)) { engine.probability(query); }
            });
            double expanded = lineageQueries(engine);
            org.probmat.prob.Estimate estimate;
            try (var deadline = org.probmat.prob.EvaluationDeadline.after(120)) { estimate = engine.estimate(query); }
            assertEquals(expanded, lineageQueries(engine), 0, "the estimate expanded the recorded lineage again");
            assertReliabilityBounds(estimate, facts, query);
        } finally {
            for (int i = 0; i < names.length; i++) {
                if (old[i] == null) System.clearProperty(names[i]);
                else System.setProperty(names[i], old[i]);
            }
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void closureProofsAreRestrictedToTheRequestedComponent(Annotation mode) throws Exception {
        String old = System.getProperty("probmat.recordMaxProofs");
        try {
            System.setProperty("probmat.recordMaxProofs", "1000");
            var facts = facts(triple("alice", "near", "bob"), .4, triple("bob", "near", "carol"), .5,
                    triple("alice", "near", "carol"), .2);
            for (int i = 0; i < 70; i++) facts.put(triple("other" + i, "near", "other" + (i + 1)), .5);
            var engine = engine(":near a owl:TransitiveProperty, owl:SymmetricProperty . :marker a owl:DatatypeProperty .", facts, mode);
            assertFalse(engine.timings().containsKey("requested_lineage_queries"));
            assertTrue(engine.recorder().log().firingCount() < 1000);
            var query = triple("alice", "near", "carol");
            assertEquals(.36, engine.probability(engine.lineageDnf(query)), 1e-12);
            assertTrue(engine.timings().get("requested_lineage_triples") < 30);
            assertEquals(.5, engine.probability(engine.lineageDnf(triple("other0", "near", "other0"))), 1e-12);
            var chain = engine.lineageDnf(triple("other0", "near", "other70"));
            assertEquals(1, chain.terms().size());
            assertEquals(70, chain.variables().size());
            assertEquals(Math.scalb(1.0, -70), engine.probability(chain), 1e-30);
        } finally {
            if (old == null) System.clearProperty("probmat.recordMaxProofs"); else System.setProperty("probmat.recordMaxProofs", old);
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void symmetricSelfClosureUsesOnlyIncidentEdgeProofs(Annotation mode) throws Exception {
        String old = System.getProperty("probmat.closureProofMaxWork");
        try {
            System.setProperty("probmat.closureProofMaxWork", "10");
            var facts = facts(triple("alice", "near", "bob"), .4, triple("bob", "near", "alice"), .1,
                    triple("alice", "near", "carol"), .5);
            for (int i = 0; i < 70; i++) {
                facts.put(triple(i == 0 ? "bob" : "other" + i, "near", "other" + (i + 1)), .5);
            }
            var engine = engine(":near a owl:TransitiveProperty, owl:SymmetricProperty . :marker a owl:DatatypeProperty .", facts, mode);
            var lineage = engine.lineageDnf(triple("alice", "near", "alice"));
            assertEquals(3, lineage.variables().size());
            assertEquals(3, lineage.terms().size());
            assertTrue(lineage.terms().stream().allMatch(t -> t.cardinality() == 1));
            assertEquals(.73, engine.probability(lineage), 1e-12);
            assertTrue(engine.timings().get("requested_lineage_triples") < 10);
        } finally {
            if (old == null) System.clearProperty("probmat.closureProofMaxWork"); else System.setProperty("probmat.closureProofMaxWork", old);
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void symmetricBridgeDoesNotExpandAttachedCycles(Annotation mode) throws Exception {
        String old = System.getProperty("probmat.closureProofMaxWork");
        try {
            System.setProperty("probmat.closureProofMaxWork", "10");
            var facts = facts(triple("alice", "near", "bob"), .4);
            for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) {
                facts.put(triple(i == 0 ? "bob" : "other" + i, "near", "other" + j), .5);
            }
            var engine = engine(":near a owl:TransitiveProperty, owl:SymmetricProperty . :marker a owl:DatatypeProperty .", facts, mode);
            var lineage = engine.lineageDnf(triple("alice", "near", "bob"));
            assertEquals(1, lineage.variables().size());
            assertEquals(1, lineage.terms().size());
            assertEquals(.4, engine.probability(lineage), 1e-12);
            assertTrue(engine.timings().get("requested_lineage_triples") < 5);
        } finally {
            if (old == null) System.clearProperty("probmat.closureProofMaxWork"); else System.setProperty("probmat.closureProofMaxWork", old);
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void lazyClosureIncludesDerivedEdgesAndRecursiveFeedback(Annotation mode) throws Exception {
        var facts = facts(triple("a", "near", "b"), .5, triple("b", "step", "c"), .4,
                triple("a", "near", "c"), .1, triple("c", "near", "d"), .8);
        var engine = engine(":near a owl:TransitiveProperty ; owl:propertyChainAxiom (:near :step) . "
                + ":marker a owl:DatatypeProperty .", facts, mode);
        var query = triple("a", "near", "d");
        assertEquals(.224, engine.probability(engine.lineageDnf(query)), 1e-12);
        assertEquals(.224, engine.probability(query), 1e-12);
        assertEquals(0, engine.probability(engine.lineageDnf(triple("d", "near", "a"))), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void lazyClosureKeepsConflictsAndSharedEvents(Annotation mode) throws Exception {
        var facts = facts(triple("alice", "near", "bob"), .5, triple("bob", "near", "carol"), .4,
                type("alice", "Forbidden"), .3);
        var engine = engine(":near a owl:TransitiveProperty . :marker a owl:DatatypeProperty . "
                + "[ owl:onProperty :near ; owl:hasValue :carol ] rdfs:subClassOf :Member . "
                + ":Member owl:disjointWith :Forbidden .", facts, mode);
        var query = triple("alice", "near", "carol");
        assertEquals(.2, engine.probability(engine.lineageDnf(query)), 1e-12);
        assertEquals(.94, engine.consistency(), 1e-12);
        assertEquals(.14 / .94, engine.conditionalProbability(query).orElseThrow(), 1e-12);
        assertEquals(.14 / .94, engine.conditionalProbability(type("alice", "Member")).orElseThrow(), 1e-12);
    }

    private static void verify(ProbMatEngine engine, Triple query, Map<Triple, Double> facts, IntPredicate expected) {
        List<Triple> variables = List.copyOf(facts.keySet());
        var dnf = engine.lineageDnf(query);
        assertNotNull(dnf);
        var clauses = engine.fixpointClauses().get(query);
        assertNotNull(clauses);
        double probability = 0;
        for (int world = 0; world < (1 << variables.size()); world++) {
            int w = world;
            boolean actual = clauses.stream().anyMatch(c -> c.stream().allMatch(t -> {
                int i = variables.indexOf(t);
                assertTrue(i >= 0, "Only uncertain input events may occur in the simplified proof");
                return all(w, i);
            }));
            assertEquals(expected.test(world), actual, "world " + world + ": " + query);
            double weight = 1;
            for (int i = 0; i < variables.size(); i++) weight *= all(w, i) ? facts.get(variables.get(i)) : 1 - facts.get(variables.get(i));
            if (expected.test(world)) probability += weight;
        }
        assertEquals(probability, engine.probability(query), 1e-12);
    }

    private static boolean all(int world, int... bits) {
        for (int bit : bits) if ((world & (1 << bit)) == 0) return false;
        return true;
    }
    private static Map<Triple, Double> facts(Object... pairs) {
        Map<Triple, Double> out = new LinkedHashMap<>();
        for (int i = 0; i < pairs.length; i += 2) out.put((Triple)pairs[i], (Double)pairs[i + 1]);
        return out;
    }
    private static Node uri(String name) { return NodeFactory.createURI(NS + name); }
    private static Triple type(String name, String clazz) { return Triple.create(uri(name), RDF.type.asNode(), uri(clazz)); }
    private static Triple same(String a, String b) { return Triple.create(uri(a), OWL.sameAs.asNode(), uri(b)); }
    private static Triple literal(String s, String p, String value) {
        return Triple.create(uri(s), uri(p), NodeFactory.createLiteralDT(value, XSDDatatype.XSDinteger));
    }
}
