package org.probmat.query;

import static org.junit.jupiter.api.Assertions.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.api.parallel.ResourceLock;
import org.junit.jupiter.api.parallel.Resources;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;
import org.probmat.prob.NotComputed;

public class TestMaterializedQuery {
    static final String PREFIX = "PREFIX : <http://ex.org/o#> ";
    static final double EPS = 1e-9;
    @TempDir Path temporary;

    static Node iri(String local) { return NodeFactory.createURI(SmallDataset.EX + local); }
    static Triple type(String subject, String cls) { return Triple.create(iri(subject), RDF.type.asNode(), iri(cls)); }
    static Path plans(Instance instance) { return Path.of("src/test/resources/probmat-small-plans", instance.family()); }

    static void annotate(Graph graph, Triple fact, double probability, boolean direct) {
        graph.add(fact);
        Node reifier = direct ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
        if (!direct) graph.add(Triple.create(reifier, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
        graph.add(Triple.create(reifier, AnnotatedGraph.PROB,
                NodeFactory.createLiteralDT(Double.toString(probability), XSDDatatype.XSDdouble)));
    }

    static AnnotatedGraph input(Instance instance, int format) {
        Graph graph = GraphMemFactory.createDefaultGraph();
        instance.truth().aboxProb().forEach((fact, probability) -> {
            annotate(graph, fact, probability, format != 0);
            if (format == 2) {
                annotate(graph, fact, probability, false);
                annotate(graph, fact, probability, false);
            }
        });
        return AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
    }

    static Stream<Instance> instances() { return SmallDataset.instances().stream(); }

    @ParameterizedTest(name = "all routes and annotation forms: {0}")
    @MethodSource("instances")
    public void everyFactHasCompleteQueryLineageWithDefaultRecording(Instance instance) {
        for (int format = 0; format < 3; format++) {
            AnnotatedGraph input = input(instance, format);
            ProbMatEngine engine = new ProbMatEngine(PlanSet.read(plans(instance)), input, SmallDataset.rules(instance.family()));
            MaterializedQuery query = new MaterializedQuery(engine);
            var truth = instance.truth();
            for (var fact : truth.facts().values()) {
                var answer = query.facts(List.of(List.of(fact.triple(), fact.triple())));
                assertEquals(fact.pr(), answer.probability(), EPS, instance + " " + fact.triple() + " format " + format);
                if (fact.prCond() == null) assertTrue(answer.conditioned().isEmpty());
                else assertEquals(fact.prCond(), answer.conditioned().orElseThrow(), EPS, fact.triple().toString());
                Set<Set<Triple>> expected = new HashSet<>();
                for (Set<String> proof : fact.lineage()) {
                    Set<Triple> clause = new HashSet<>();
                    for (String id : proof) {
                        Triple event = truth.aboxIds().get(id);
                        if (!input.isCertain(event)) clause.add(event);
                    }
                    expected.add(clause);
                }
                Set<Set<Triple>> actual = new HashSet<>();
                for (Set<Triple> proof : answer.lineage()) {
                    Set<Triple> clause = new HashSet<>(proof);
                    clause.removeIf(input::isCertain);
                    actual.add(clause);
                }
                assertEquals(minimize(expected), minimize(actual), instance + " " + fact.triple());
            }
        }
    }

    private static Set<Set<Triple>> minimize(Set<Set<Triple>> input) {
        Set<Set<Triple>> result = new HashSet<>(input);
        result.removeIf(a -> input.stream().anyMatch(b -> !a.equals(b) && a.containsAll(b)));
        return result;
    }

    @ParameterizedTest(name = "joint probability oracle: {0}")
    @MethodSource("instances")
    public void jointAnswersMatchPossibleWorldEnumeration(Instance instance) {
        var truth = instance.truth();
        var engine = new ProbMatEngine(PlanSet.read(plans(instance)), input(instance, 2), SmallDataset.rules(instance.family()));
        var query = new MaterializedQuery(engine);
        List<Triple> facts = new ArrayList<>(truth.facts().keySet());
        List<String> uncertain = truth.aboxIds().keySet().stream().filter(id -> truth.aboxProb().get(truth.aboxIds().get(id)) < 1).toList();
        long[] bottom = masks(truth.botLineage(), uncertain);
        for (int pair = 0; pair < Math.min(8, facts.size() - 1); pair++) {
            Triple a = facts.get(pair), b = facts.get(facts.size() - 1 - pair);
            long[] left = masks(truth.facts().get(a).lineage(), uncertain), right = masks(truth.facts().get(b).lineage(), uncertain);
            double exact = 0, numerator = 0;
            for (long world = 0; world < (1L << uncertain.size()); world++) {
                if (!holds(left, world) || !holds(right, world)) continue;
                double weight = 1;
                for (int i = 0; i < uncertain.size(); i++) {
                    double p = truth.aboxProb().get(truth.aboxIds().get(uncertain.get(i)));
                    weight *= (world & (1L << i)) == 0 ? 1 - p : p;
                }
                exact += weight;
                if (!holds(bottom, world)) numerator += weight;
            }
            var answer = query.facts(List.of(List.of(a, b)));
            double grouped = new GroundConjunction(engine, MaterializedQuery.Limits.defaults()).probability(List.of(a, b, a));
            assertEquals(exact, grouped, EPS, "grouped " + a + " AND " + b);
            double tables = new GroundConjunction(engine, MaterializedQuery.Limits.defaults())
                    .probability(List.of(a, b, a), true);
            assertEquals(exact, tables, EPS, "shared tables " + a + " AND " + b);
            assertEquals(exact, answer.probability(), EPS, a + " AND " + b);
            if (truth.prCons() == 0) assertTrue(answer.conditioned().isEmpty());
            else assertEquals(numerator / truth.prCons(), answer.conditioned().orElseThrow(), EPS, a + " AND " + b);
        }
    }

    private static long[] masks(List<Set<String>> proofs, List<String> uncertain) {
        return proofs.stream().mapToLong(proof -> {
            long mask = 0;
            for (int i = 0; i < uncertain.size(); i++) if (proof.contains(uncertain.get(i))) mask |= 1L << i;
            return mask;
        }).toArray();
    }

    private static boolean holds(long[] proofs, long world) {
        for (long proof : proofs) if ((proof & world) == proof) return true;
        return false;
    }

    @Test
    public void sharedProofsAndConditioningBelongToTheWholeQuery() {
        Instance instance = new Instance("mixed", "end-to-end");
        for (int format = 0; format < 3; format++) {
            var input = input(instance, format);
            var engine = new ProbMatEngine(PlanSet.read(plans(instance)), input, SmallDataset.rules(instance.family()));
            var answer = new MaterializedQuery(engine).evaluate(PREFIX
                    + "SELECT ?x WHERE { ?x a :Employed, :PubliclyFunded }").get(0);
            assertEquals(iri("alice"), answer.bindings().get("x"));
            assertEquals(.4032, answer.probability(), EPS);
            assertEquals(72.0 / 215, answer.conditioned().orElseThrow(), EPS);
            var ask = new MaterializedQuery(engine).evaluateValues(
                    PREFIX + "ASK { :alice a :Employed, :PubliclyFunded }").get(0);
            assertEquals(answer.probability(), ask.probability(), EPS);
            assertEquals(answer.conditioned().orElseThrow(), ask.conditioned().orElseThrow(), EPS);
            assertNotEquals(engine.probability(type("alice", "Employed")) * engine.probability(type("alice", "PubliclyFunded")),
                    answer.probability(), EPS);
        }
    }

    @Test
    public void joinsProjectionUnionAndMetadataPreserveSharedEvents() throws Exception {
        Path plans = studentPlans();
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("alice", "Student"), .5, false);
        annotate(graph, type("alice", "Scholar"), .4, true);
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        var engine = new ProbMatEngine(PlanSet.read(plans), input, Rule.parseRules(Files.readString(plans.resolve("rules.jena"))));
        var query = new MaterializedQuery(engine, MaterializedQuery.metadata(input), MaterializedQuery.Limits.defaults());
        assertEquals(.7, query.evaluateValues(PREFIX + "ASK { :alice a :Person, :Person }").get(0).probability(), EPS);
        assertEquals(.5, query.evaluateValues(PREFIX + "ASK { :alice a :Student, :Person }").get(0).probability(), EPS);
        assertEquals(0, query.evaluateValues(PREFIX + "ASK { :nobody a :Person }").get(0).probability(), EPS);
        assertEquals(.5, query.evaluate(PREFIX + "ASK { :alice a :Student, :Person }").get(0).probability(), EPS);
        assertEquals(.7, query.evaluate(PREFIX + "SELECT ?x { { ?x a :Student } UNION { ?x a :Scholar } }").get(0).probability(), EPS);
        assertEquals(.7, query.evaluate(PREFIX + "SELECT DISTINCT ?x { ?x a ?c }").get(0).probability(), EPS);
        assertEquals(.5, query.evaluate(PREFIX + "ASK { { :alice a :Student } UNION { :alice a :Student, :Person } }").get(0).probability(), EPS);
        assertEquals(.2, query.evaluate(PREFIX + "ASK { :alice a :Student, :Scholar }").get(0).probability(), EPS);
        assertEquals(1, query.evaluate("ASK {}").get(0).probability());
        assertEquals(0, query.evaluate(PREFIX + "ASK { :bob a :Person }").get(0).probability());
        assertTrue(query.evaluate(PREFIX + "SELECT ?x { ?x a :Missing }").isEmpty());
        assertEquals(.5, query.evaluate(PREFIX + "SELECT ?x { ?x a :Person, :Student FILTER(sameTerm(?x, :alice)) }")
                .get(0).probability(), EPS);
        String meta = PREFIX + "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> "
                + "ASK { :alice a :Student, :Person . GRAPH <urn:probmat:metadata> { "
                + "?r rdf:reifies <<( :alice a :Student )>> } }";
        assertEquals(.5, query.evaluate(meta).get(0).probability(), EPS);
        assertEquals(query.evaluate(meta), query.evaluateValues(meta));
        assertEquals(1, query.evaluate("ASK { GRAPH <urn:probmat:metadata> { ?s ?p ?o } }").get(0).probability());
        String metadataVariables = PREFIX + "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> "
                + "SELECT ?x { ?x a :Student, :Person . GRAPH <urn:probmat:metadata> { "
                + "?r rdf:reifies <<( ?x a :Student )>> } }";
        assertEquals(.5, query.evaluate(metadataVariables).get(0).probability(), EPS);
        assertEquals(.5, query.evaluate(PREFIX + "SELECT ?x { ?x a :Student . { SELECT ?y { ?y a :Person } } }")
                .get(0).probability(), EPS);
        assertEquals(.5, query.evaluate(PREFIX + "SELECT ?x { ?x a :Student . { FILTER(!BOUND(?x)) } }")
                .get(0).probability(), EPS);
    }

    @Test
    public void sharedTableEliminationDistinguishesAlternativesFromDependencies() throws Exception {
        Path plans = studentPlans();
        Graph graph = GraphMemFactory.createDefaultGraph();
        Triple a = type("alice", "Student"), b = type("bob", "Student");
        Triple c = type("charlie", "Student"), d = type("dee", "Student");
        annotate(graph, a, .5, true);
        annotate(graph, b, .4, true);
        annotate(graph, c, .2, true);
        annotate(graph, d, .3, true);
        var engine = new ProbMatEngine(PlanSet.read(plans), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(plans.resolve("rules.jena"))));
        var common = List.of(List.of(Set.of(a, c), Set.of(b, c)), List.of(Set.of(a, d), Set.of(b, d)));
        var different = List.of(List.of(Set.of(a, c), Set.of(b)), List.of(Set.of(b, d), Set.of(a)));
        var chain = List.of(List.of(Set.of(a), Set.of(b)), List.of(Set.of(b), Set.of(c)), List.of(Set.of(c), Set.of(d)));
        var limits = MaterializedQuery.Limits.defaults();
        assertEquals(.7 * .2 * .3, new SharedEventTables(engine, new QueryLineage.Budget(limits)).probability(common), EPS);
        assertEquals(.5*.4 + .5*.6*.2 + .5*.4*.3,
                new SharedEventTables(engine, new QueryLineage.Budget(limits)).probability(different), EPS);
        assertEquals(.4*(.2+.8*.3) + .6*.5*.2,
                new SharedEventTables(engine, new QueryLineage.Budget(limits)).probability(chain), EPS);
        var tiny = new QueryLineage.Budget(new MaterializedQuery.Limits(65536, 100000, 1));
        assertThrows(NotComputed.class, () -> new SharedEventTables(engine, tiny).probability(chain));
    }

    @Test
    public void projectedIndicesMatchDirectLookupAndConsumeTheSameQueryBudget() {
        var scope = List.of(42, 0, 9, 6, 3);
        var local = List.of(6, 42, 3);
        var sufficient = new QueryLineage.Budget(new MaterializedQuery.Limits(100, 100, 34));
        int[] actual = SharedEventTables.projection(scope, local, sufficient);
        for (int i = 0; i < 32; i++) {
            int expected = ((i >> 3) & 1) | ((i & 1) << 1) | ((i >> 2) & 4);
            assertEquals(expected, actual[i]);
        }
        assertThrows(NotComputed.class, sufficient::work);
        var shortByOne = new QueryLineage.Budget(new MaterializedQuery.Limits(100, 100, 33));
        assertThrows(NotComputed.class, () -> SharedEventTables.projection(scope, local, shortByOne));
        assertThrows(NotComputed.class, () -> SharedEventTables.projection(java.util.Collections.nCopies(17, 0),
                local, new QueryLineage.Budget(MaterializedQuery.Limits.defaults())));
    }

    @Test
    public void projectedTablesMatchPossibleWorldsWithReifiersDirectAndMixedAnnotations() throws Exception {
        Path plans = studentPlans();
        Triple a = type("alice", "Student"), b = type("bob", "Student"), c = type("chris", "Student");
        var ab = List.of(Set.of(a), Set.of(b));
        var factors = List.of(ab, List.of(Set.of(b), Set.of(c)), List.of(Set.of(c), Set.of(a)), ab);
        // At least two of the three independent assertions must be true. Repeating ab adds no event.
        double expected = .5 * .4 + .4 * .2 + .2 * .5 - 2 * .5 * .4 * .2;
        for (int format = 0; format < 3; format++) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            for (int pass = 0; pass < (format == 2 ? 3 : 1); pass++) {
                boolean direct = format == 1 || (format == 2 && pass == 0);
                annotate(graph, a, .5, direct);
                annotate(graph, b, .4, direct);
                annotate(graph, c, .2, direct);
            }
            var engine = new ProbMatEngine(PlanSet.read(plans), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                    Rule.parseRules(Files.readString(plans.resolve("rules.jena"))));
            for (boolean projected : List.of(false, true)) {
                var budget = new QueryLineage.Budget(MaterializedQuery.Limits.defaults());
                assertEquals(expected, new SharedEventTables(engine, budget).probability(factors, projected), EPS);
            }
        }
    }

    @Test
    @ResourceLock(Resources.SYSTEM_PROPERTIES)
    public void pairedControlsPreserveProbabilitiesAndConditioningAcrossAnnotations() {
        var instance = new Instance("mixed", "end-to-end");
        var plans = PlanSet.read(plans(instance));
        var rules = SmallDataset.rules(instance.family());
        var employed = type("alice", "Employed");
        var region = type("lab", "InRegion");
        String oldSafe = System.getProperty("probmat.safeLineage");
        String oldSkip = System.getProperty("probmat.skipReadOnce");
        try {
            for (int format = 0; format < 3; format++) {
                var input = input(instance, format);
                System.clearProperty("probmat.safeLineage");
                System.clearProperty("probmat.skipReadOnce");
                var normal = new ProbMatEngine(plans, input, rules);
                System.setProperty("probmat.safeLineage", "Employed");
                System.setProperty("probmat.skipReadOnce", "InRegion");
                var control = new ProbMatEngine(plans, input, rules);
                assertEquals("safe_lineage", control.route(employed));
                assertNotEquals(control.route(employed), normal.route(employed));
                for (Triple fact : List.of(employed, region)) {
                    assertEquals(instance.truth().facts().get(fact).pr(), control.probability(fact), EPS);
                    assertEquals(normal.conditionalProbability(fact).orElseThrow(),
                            control.conditionalProbability(fact).orElseThrow(), EPS);
                }
                System.setProperty("probmat.safeLineage", "InRegion");
                assertThrows(IllegalArgumentException.class, () -> new ProbMatEngine(plans, input, rules));
            }
        } finally {
            restore("probmat.safeLineage", oldSafe);
            restore("probmat.skipReadOnce", oldSkip);
        }
    }

    @Test
    @ResourceLock(Resources.SYSTEM_PROPERTIES)
    public void valuesModesPreserveGroundAskAndFallBackForVariablePatterns() throws Exception {
        Path plans = studentPlans();
        var rules = Rule.parseRules(Files.readString(plans.resolve("rules.jena")));
        String oldTables = System.getProperty("probmat.querySharedTables");
        String oldProjected = System.getProperty("probmat.queryProjectedTables");
        try {
            for (int format = 0; format < 3; format++) {
                Graph graph = GraphMemFactory.createDefaultGraph();
                for (int pass = 0; pass < (format == 2 ? 3 : 1); pass++) {
                    boolean direct = format == 1 || (format == 2 && pass == 0);
                    annotate(graph, type("alice", "Student"), .5, direct);
                    annotate(graph, type("alice", "Scholar"), .4, direct);
                }
                var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
                var engine = new ProbMatEngine(PlanSet.read(plans), input, rules);
                var query = new MaterializedQuery(engine);
                String select = PREFIX + "SELECT ?x { ?x a :Student, :Person }";
                String ask = PREFIX + "ASK { :alice a :Person, :Student, :Person }";
                for (int mode = 0; mode < 3; mode++) {
                    System.setProperty("probmat.querySharedTables", Boolean.toString(mode > 0));
                    System.setProperty("probmat.queryProjectedTables", Boolean.toString(mode == 2));
                    var value = query.evaluateValues(ask).get(0);
                    assertEquals(.5, value.probability(), EPS);
                    assertEquals(.5, value.conditioned().orElseThrow(), EPS);
                    assertEquals(query.evaluate(select), query.evaluateValues(select));
                    var tiny = new MaterializedQuery(engine, MaterializedQuery.metadata(input),
                            new MaterializedQuery.Limits(100, 100, 1));
                    assertThrows(NotComputed.class, () -> tiny.evaluateValues(ask));
                }
            }
        } finally {
            restore("probmat.querySharedTables", oldTables);
            restore("probmat.queryProjectedTables", oldProjected);
        }
    }

    private static void restore(String key, String value) {
        if (value == null) System.clearProperty(key);
        else System.setProperty(key, value);
    }

    Path studentPlans() throws Exception {
        Path tbox = temporary.resolve("tbox.ttl");
        Files.writeString(tbox, PREFIX.replace("PREFIX", "@prefix").trim() + " .\n"
                + "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n"
                + ":Student rdfs:subClassOf :Person . :Scholar rdfs:subClassOf :Person .\n");
        Path plans = temporary.resolve("plans");
        PlanGenerator.generate(tbox, plans);
        return plans;
    }

    @Test
    public void unrecordedSafeFactsWithoutPlanFilesAreReplayedInsteadOfTreatedAsFalse() throws Exception {
        Path plans = studentPlans();
        Files.delete(plans.resolve("source.json"));
        Path descriptor = plans.resolve("plans.json");
        var json = org.apache.jena.atlas.json.JSON.parseAny(Files.readString(descriptor)).getAsObject();
        var relations = json.get("relations").getAsObject();
        for (String name : relations.keys()) relations.get(name).getAsObject().remove("plan_file");
        Files.writeString(descriptor, org.apache.jena.atlas.json.JSON.toString(json));
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("alice", "Student"), .5, true);
        annotate(graph, type("alice", "Person"), .4, true);
        var engine = new ProbMatEngine(PlanSet.read(plans), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(plans.resolve("rules.jena"))));
        assertFalse(engine.recorder().dictionary().lookup(type("alice", "Person")) >= 0);
        assertEquals(.7, engine.probability(engine.lineageDnf(type("alice", "Person"))), EPS);
        assertEquals(.5, new MaterializedQuery(engine).evaluate(PREFIX + "ASK { :alice a :Student, :Person }").get(0).probability(), EPS);
        assertEquals(0, engine.probability(engine.lineageDnf(type("nobody", "Person"))));
    }

    @Test
    public void unsupportedOperatorsAndExhaustedBudgetsDoNotReturnPartialAnswers() throws Exception {
        Path plans = studentPlans();
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("alice", "Student"), .5, true);
        annotate(graph, type("alice", "Scholar"), .4, true);
        var engine = new ProbMatEngine(PlanSet.read(plans), AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(plans.resolve("rules.jena"))));
        var query = new MaterializedQuery(engine);
        for (String text : List.of("ASK { ?s ?p ?o OPTIONAL { ?s ?p2 ?o2 } }", "ASK { ?s ?p ?o MINUS { ?s ?p2 ?o2 } }",
                "SELECT (COUNT(*) AS ?n) { ?s ?p ?o }", "ASK { ?s <urn:p>+ ?o }", "ASK { SERVICE <urn:remote> { ?s ?p ?o } }",
                "ASK { FILTER EXISTS { ?s ?p ?o } }", "SELECT ?s { ?s ?p ?o } LIMIT 1", "ASK { FILTER(RAND() < 0.5) }")) {
            assertThrows(IllegalArgumentException.class, () -> query.evaluate(text), text);
        }
        for (var limit : List.of(new MaterializedQuery.Limits(1, 100, 100000), new MaterializedQuery.Limits(100, 1, 100000),
                new MaterializedQuery.Limits(100, 100, 1))) {
            var limited = new MaterializedQuery(engine, GraphMemFactory.createDefaultGraph(), limit);
            assertThrows(NotComputed.class, () -> limited.evaluate(PREFIX + "SELECT ?x { ?x a ?c }"));
        }
    }
}
