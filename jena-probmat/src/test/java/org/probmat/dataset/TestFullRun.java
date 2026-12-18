package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import org.apache.jena.graph.Graph;
import org.apache.jena.atlas.json.JSON;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;

public class TestFullRun {
    @TempDir Path temporary;
    enum Annotation { A, B, MIXED, DUPLICATE }

    private static void annotate(Graph graph, Triple fact, double p, Annotation mode) {
        graph.add(fact);
        for (boolean direct : mode == Annotation.A ? List.of(false) : mode == Annotation.B ? List.of(true) : List.of(false, true)) {
            for (int i = 0; i < (mode == Annotation.DUPLICATE ? 2 : 1); i++) {
                var subject = direct ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
                if (!direct) graph.add(Triple.create(subject, org.apache.jena.vocabulary.RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
                graph.add(Triple.create(subject, AnnotatedGraph.PROB, NodeFactory.createLiteralByValue(p)));
            }
        }
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void fullInventoryIncludesCertainUnplannedFactsAndRecoversAfterTimeout(Annotation mode) throws Exception {
        Path tbox = temporary.resolve("tbox.ttl"), bundle = temporary.resolve("plans");
        Files.writeString(tbox, "@prefix : <http://ex.org/> . @prefix owl: <http://www.w3.org/2002/07/owl#> . :r a owl:TransitiveProperty .");
        PlanGenerator.generate(tbox, bundle);
        var graph = GraphMemFactory.createDefaultGraph();
        Triple ab = fact("a", "r", "b"), bc = fact("b", "r", "c"), ac = fact("a", "r", "c");
        Triple unplanned = fact("a", "metadata", "x");
        annotate(graph, ab, .5, mode);
        annotate(graph, bc, .8, mode);
        annotate(graph, unplanned, 1, mode);
        var engine = new ProbMatEngine(PlanSet.read(bundle), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
        Path output = temporary.resolve("inventory");
        FullRun.inventory(engine, output);
        var facts = new HashSet<String>();
        for (String line : Files.readAllLines(output.resolve("targets.jsonl")))
            assertTrue(facts.add(JSON.parseAny(line).getAsObject().get("fact").getAsString().value()));
        assertEquals(engine.graph().size(), facts.size());
        assertTrue(facts.contains(DatasetCheck.nt(unplanned)));
        var certain = FullRun.evaluate(engine, unplanned, 1, true, 1);
        assertEquals("computed", certain.get("status"));
        assertEquals(1.0, certain.get("pr"));
        var timedOut = FullRun.evaluate(engine, ac, 1, true, 1e-12);
        assertEquals("fact_timeout", timedOut.get("failure_class"));
        var retried = FullRun.evaluate(engine, ac, 1, true, 10);
        assertEquals("computed", retried.get("status"));
        assertEquals(.4, (Double) retried.get("pr"), 1e-12);
        assertEquals(.4, (Double) retried.get("pr_given_cons"), 1e-12);
    }

    private static String eventId(Triple event) throws Exception {
        byte[] digest = java.security.MessageDigest.getInstance("SHA-256")
                .digest(DatasetCheck.nt(event).getBytes(java.nio.charset.StandardCharsets.UTF_8));
        return java.util.HexFormat.of().formatHex(digest).substring(0, FullRun.EVENT_ID_LENGTH);
    }

    private static List<String> clause(Triple... events) throws Exception {
        var ids = new java.util.ArrayList<String>();
        for (Triple event : events) ids.add(eventId(event));
        java.util.Collections.sort(ids);
        return ids;
    }

    /** The lineage of a fact with two proofs is reported as two sorted clauses of event ids. */
    @org.junit.jupiter.api.Test
    void lineageIsReportedAsClausesOfEventIds() throws Exception {
        Path tbox = temporary.resolve("lineage.ttl"), bundle = temporary.resolve("lineage-plans");
        Files.writeString(tbox, "@prefix : <http://ex.org/> . @prefix owl: <http://www.w3.org/2002/07/owl#> . "
                + ":r a owl:TransitiveProperty . :s owl:propertyChainAxiom ( :r :q ) .");
        PlanGenerator.generate(tbox, bundle);
        var graph = GraphMemFactory.createDefaultGraph();
        Triple ab = fact("a", "r", "b"), bc = fact("b", "r", "c"), ad = fact("a", "r", "d"), dc = fact("d", "r", "c");
        Triple ce = fact("c", "q", "e"), certain = fact("c", "q", "f");
        annotate(graph, ab, .5, Annotation.A);
        annotate(graph, bc, .8, Annotation.A);
        annotate(graph, ad, .6, Annotation.A);
        annotate(graph, dc, .7, Annotation.A);
        annotate(graph, ce, .9, Annotation.A);
        annotate(graph, certain, 1, Annotation.A);
        var engine = new ProbMatEngine(PlanSet.read(bundle), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
        var closure = FullRun.evaluateWithLineageAndBounds(engine, fact("a", "r", "c"), 1, true, 10);
        assertEquals("computed", closure.get("status"));
        assertEquals(1 - (1 - .4) * (1 - .42), (Double) closure.get("pr"), 1e-12);
        var expected = new java.util.ArrayList<>(List.of(clause(ab, bc), clause(ad, dc)));
        expected.sort(java.util.Comparator.comparing(c -> String.join(" ", c)));
        assertEquals(expected, closure.get("lineage"));
        assertNull(closure.get("pr_lower"));
        var chained = FullRun.evaluateWithLineageAndBounds(engine, fact("a", "s", "e"), 1, true, 10);
        var expectedChained = new java.util.ArrayList<>(List.of(clause(ab, bc, ce), clause(ad, dc, ce)));
        expectedChained.sort(java.util.Comparator.comparing(c -> String.join(" ", c)));
        assertEquals(expectedChained, chained.get("lineage"));
        assertEquals(.9 * (1 - (1 - .4) * (1 - .42)), (Double) chained.get("pr"), 1e-12);
        // a certain triple in a proof is left out of the clause, whatever plan recorded the proof
        var throughCertain = FullRun.evaluateWithLineageAndBounds(engine, fact("b", "s", "f"), 1, true, 10);
        assertEquals(List.of(clause(bc)), throughCertain.get("lineage"));
        assertFalse(FullRun.evaluateWithLineageAndBounds(engine, certain, 1, true, 10).containsKey("lineage"));
        assertFalse(FullRun.evaluate(engine, fact("a", "r", "c"), 1, true, 10).containsKey("lineage"));
        String key = "probmat.reportLineageTerms";
        System.setProperty(key, "1");
        try {
            var large = FullRun.evaluateWithLineageAndBounds(engine, fact("a", "r", "c"), 1, true, 10);
            assertTrue(large.containsKey("lineage"));
            assertNull(large.get("lineage"));
            assertEquals(2, large.get("lineage_terms"));
        } finally {
            System.clearProperty(key);
        }
    }

    /** A fact without an exact value keeps the status not_computed and gets sound bounds. */
    @org.junit.jupiter.api.Test
    void factsBeyondTheLimitsGetBounds() throws Exception {
        int bounded = 0;
        for (SmallDataset.Instance inst : SmallDataset.instances()) {
            ProbMatEngine full = TestIncompleteLineageBounds.engine(inst, null);
            ProbMatEngine small = TestIncompleteLineageBounds.engine(inst, "1");
            var bottom = ProbMatEngine.bottomNode(PlanSet.read(TestDatasetSafePlans.plans(inst.family())));
            for (Triple f : full.materialization()) {
                if (f.getSubject().equals(bottom) || small.planFor(f) == null) continue;
                var row = FullRun.evaluateWithLineageAndBounds(small, f, 0, false, 10);   // no conditional value
                if ("computed".equals(row.get("status"))) {
                    assertNull(row.get("pr_lower"), inst + " " + f);
                    continue;
                }
                assertEquals("not_computed", row.get("status"));
                assertEquals("calculation_limit", row.get("failure_class"));
                double exact = full.estimate(f).lower(), upper = full.estimate(f).upper();
                double lower = (Double) row.get("pr_lower");
                assertTrue(lower <= upper + 1e-9 && (Double) row.get("pr_upper") >= exact - 1e-9, inst + " " + f);
                assertNotNull(row.get("bounds_method"));
                assertFalse(FullRun.evaluate(small, f, 0, false, 10).containsKey("pr_lower"));
                bounded++;
            }
        }
        assertTrue(bounded > 0, "no fact was bounded");
    }

    private static Triple fact(String s, String p, String o) {
        return Triple.create(NodeFactory.createURI("http://ex.org/" + s), NodeFactory.createURI("http://ex.org/" + p), NodeFactory.createURI("http://ex.org/" + o));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void internalKeyFactsUseTheirRecordedProofs(Annotation mode) throws Exception {
        Path tbox = temporary.resolve("key.ttl"), bundle = temporary.resolve("keys");
        Files.writeString(tbox, "@prefix : <http://ex.org/> . @prefix owl: <http://www.w3.org/2002/07/owl#> . :Student owl:hasKey (:id) . :id a owl:DatatypeProperty .");
        PlanGenerator.generate(tbox, bundle);
        var graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, Triple.create(NodeFactory.createURI("http://ex.org/alice"),
                org.apache.jena.vocabulary.RDF.type.asNode(), NodeFactory.createURI("http://ex.org/Student")), .9, mode);
        annotate(graph, Triple.create(NodeFactory.createURI("http://ex.org/alice"), NodeFactory.createURI("http://ex.org/id"),
                NodeFactory.createLiteralString("7")), .4, mode);
        var plans = PlanSet.read(bundle);
        var engine = new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
        var keys = engine.graph().find().filterKeep(t -> t.getPredicate().getURI().startsWith("urn:probmat:internal:key:")).toList();
        assertEquals(1, keys.size());
        var key = keys.get(0);
        var plan = plans.relations().get(key.getPredicate().getURI());
        assertNotNull(plan);
        assertSame(plan, engine.planFor(key));
        assertEquals(PlanSet.Kind.LINEAGE, plan.kind());
        assertEquals(.4, engine.probability(key), 1e-12);
        assertEquals(.4, engine.conditionalProbability(key).orElseThrow(), 1e-12);
        assertNull(plans.relationOf(Triple.create(key.getSubject(),
                NodeFactory.createURI("urn:probmat:internal:unknown"), key.getObject())));
        var result = FullRun.evaluate(engine, keys.get(0), engine.consistency(), engine.consistent(), 10);
        assertEquals("computed", result.get("status"));
        assertEquals(true, result.get("internal"));
        assertEquals(plan.name(), result.get("relation"));
        assertEquals("lineage", result.get("plan"));
        assertEquals("lineage", result.get("route"));
        assertEquals(.4, (Double) result.get("pr"), 1e-12);
        assertEquals(.4, (Double) result.get("pr_given_cons"), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void internalClassFactsUseTheirGeneratedPlans(Annotation mode) throws Exception {
        Path tbox = temporary.resolve("intersection.ttl"), bundle = temporary.resolve("intersection");
        Files.writeString(tbox, "@prefix : <http://ex.org/> . @prefix owl: <http://www.w3.org/2002/07/owl#> . "
                + "[ owl:intersectionOf (:Student :Employee) ] owl:hasKey (:id) . :id a owl:DatatypeProperty .");
        PlanGenerator.generate(tbox, bundle);
        var graph = GraphMemFactory.createDefaultGraph();
        var alice = NodeFactory.createURI("http://ex.org/alice");
        var type = org.apache.jena.vocabulary.RDF.type.asNode();
        annotate(graph, Triple.create(alice, type, NodeFactory.createURI("http://ex.org/Student")), .9, mode);
        annotate(graph, Triple.create(alice, type, NodeFactory.createURI("http://ex.org/Employee")), .8, mode);
        annotate(graph, Triple.create(alice, NodeFactory.createURI("http://ex.org/id"),
                NodeFactory.createLiteralString("7")), .4, mode);
        var plans = PlanSet.read(bundle);
        var engine = new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
        var helpers = engine.graph().find(alice, type, org.apache.jena.graph.Node.ANY)
                .filterKeep(t -> t.getObject().isURI() && t.getObject().getURI().startsWith("urn:probmat:internal:class:"))
                .toList();
        assertEquals(1, helpers.size());
        var helper = helpers.get(0);
        var plan = plans.relations().get(helper.getObject().getURI());
        assertNotNull(plan);
        assertSame(plan, engine.planFor(helper));
        assertEquals(1, plan.arity());
        assertEquals(PlanSet.Kind.LINEAGE, plan.kind());
        assertEquals(.72, engine.probability(helper), 1e-12);
        var result = FullRun.evaluate(engine, helper, engine.consistency(), engine.consistent(), 10);
        assertEquals("computed", result.get("status"));
        assertEquals(true, result.get("internal"));
        assertEquals(plan.name(), result.get("relation"));
        assertEquals("lineage", result.get("plan"));
        assertEquals("lineage", result.get("route"));
        assertEquals(.72, (Double) result.get("pr_given_cons"), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void internalKeyPlansRetainConditioningDependencies(Annotation mode) throws Exception {
        Path tbox = temporary.resolve("conflict.ttl"), bundle = temporary.resolve("conflict");
        Files.writeString(tbox, "@prefix : <http://ex.org/> . @prefix owl: <http://www.w3.org/2002/07/owl#> . "
                + "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . "
                + ":Student owl:hasKey (:id) ; owl:disjointWith :Employee . "
                + ":id a owl:DatatypeProperty ; rdfs:domain :Student .");
        PlanGenerator.generate(tbox, bundle);
        var graph = GraphMemFactory.createDefaultGraph();
        var alice = NodeFactory.createURI("http://ex.org/alice");
        annotate(graph, Triple.create(alice, org.apache.jena.vocabulary.RDF.type.asNode(),
                NodeFactory.createURI("http://ex.org/Employee")), .5, mode);
        annotate(graph, Triple.create(alice, NodeFactory.createURI("http://ex.org/id"),
                NodeFactory.createLiteralString("7")), .4, mode);
        var engine = new ProbMatEngine(PlanSet.read(bundle), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
        var keys = engine.graph().find().filterKeep(t -> t.getPredicate().getURI().startsWith("urn:probmat:internal:key:")).toList();
        assertEquals(1, keys.size());
        var key = keys.get(0);
        assertFalse(engine.planFor(key).touchedGroups().isEmpty());
        assertEquals(.8, engine.consistency(), 1e-12);
        assertEquals(.4, engine.probability(key), 1e-12);
        assertEquals(.25, engine.conditionalProbability(key).orElseThrow(), 1e-12);
        var result = FullRun.evaluate(engine, key, engine.consistency(), engine.consistent(), 10);
        assertEquals("computed", result.get("status"));
        assertEquals("lineage", result.get("plan"));
        assertEquals("lineage", result.get("route"));
        assertEquals(.4, (Double) result.get("pr"), 1e-12);
        assertEquals(.25, (Double) result.get("pr_given_cons"), 1e-12);
    }
}
