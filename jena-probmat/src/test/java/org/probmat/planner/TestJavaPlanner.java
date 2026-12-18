package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.RuleModel.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestJavaPlanner {
    @TempDir static Path generated;
    private static final Map<String, PlanSet> plans = new HashMap<>();
    private static final Map<String, List<Rule>> rules = new HashMap<>();
    static Stream<String> families() { return SmallDataset.instances().stream().map(Instance::family).distinct(); }
    static Stream<Instance> instances() { return SmallDataset.instances().stream(); }

    @BeforeAll static void generate() throws Exception {
        for (String family : families().toList()) {
            Path output = generated.resolve(family);
            PlanGenerator.generate(SmallDataset.familyDir(family).resolve("tbox.ttl"), output);
            plans.put(family, PlanSet.read(output));
            rules.put(family, Rule.parseRules(Files.readString(output.resolve("rules.jena"))));
        }
    }

    @ParameterizedTest @MethodSource("families")
    public void rulesAndClassificationsMatchTheReference(String family) throws Exception {
        Ontology ontology = TBoxCompiler.read(SmallDataset.familyDir(family).resolve("tbox.ttl"));
        List<Set<Atom>> expected = new ArrayList<>();
        for (JsonValue value : JSON.parseAny(Files.readString(SmallDataset.familyDir(family).resolve("rules.json"))).getAsArray()) {
            var rule = value.getAsObject();
            List<Atom> body = new ArrayList<>();
            for (JsonValue atom : rule.get("body").getAsArray()) body.add(atom(atom));
            expected.add(ruleQuery(new RuleSpec(body, atom(rule.get("head")))));
        }
        List<Set<Atom>> actual = ontology.rules().stream().map(TestJavaPlanner::ruleQuery).toList();
        assertEquals(expected.size(), actual.size(), family + " rule count");
        for (Set<Atom> rule : expected) assertTrue(actual.stream().anyMatch(a -> equivalent(rule, a)), family + " missing rule " + rule);
        var reference = JSON.parse(Files.readString(SmallDataset.familyDir(family).resolve("family.json")));
        var relations = reference.get("relations").getAsObject();
        assertEquals(relations.size(), plans.get(family).relations().size(), family + " relation count");
        for (String name : relations.keys()) {
            var relation = relations.get(name).getAsObject();
            var got = plans.get(family).relations().get(name);
            assertNotNull(got, family + "/" + name);
            String route = relation.get("plan").getAsString().value();
            String gotRoute = got.kind().name().toLowerCase(java.util.Locale.ROOT);
            // The reference keeps nesting (L1-nonhier) on lineage plans; the Java planner refines a nesting relation
            // whose rewriting has one projected variable per level into a nested guarded plan with a collision guard.
            boolean nestedRefinement = route.equals("lineage") && gotRoute.equals("guarded")
                    && got.level().equals("L1-nonhier") && got.guard() != null;
            if (!nestedRefinement) assertEquals(route, gotRoute, family + "/" + name + " route");
            assertEquals(relation.get("classifier_level").getAsString().value(), got.level(), family + "/" + name + " level");
        }
        var groups = reference.get("groups").getAsArray();
        assertEquals(groups.size(), plans.get(family).groups().size(), family + " bottom group count");
        for (var value : groups) {
            var group = value.getAsObject();
            Set<String> members = new HashSet<>();
            group.get("relations").getAsArray().forEach(r -> members.add(r.getAsString().value()));
            var got = plans.get(family).groups().stream().filter(g -> new HashSet<>(g.relations()).equals(members))
                    .findFirst().orElseThrow(() -> new AssertionError(family + " missing bottom group " + members));
            assertEquals(group.get("safe").getAsBoolean().value(), got.safe(), family + " group safety " + members);
        }
    }

    @ParameterizedTest @MethodSource("instances")
    public void generatedPlansMatchWorldEnumerationForBothAnnotationForms(Instance instance) {
        for (boolean directTerms : List.of(false, true)) for (boolean directPlans : List.of(false, true)) {
            check(instance, directTerms, directPlans);
        }
    }

    private static void check(Instance instance, boolean directTerms, boolean directPlans) {
        var truth = instance.truth();
        Graph graph = GraphMemFactory.createDefaultGraph();
        truth.aboxProb().forEach((fact, probability) -> {
            graph.add(fact);
            var subject = directTerms ? NodeFactory.createTripleTerm(fact) : NodeFactory.createBlankNode();
            if (!directTerms) graph.add(Triple.create(subject, RDF.reifies.asNode(), NodeFactory.createTripleTerm(fact)));
            graph.add(Triple.create(subject, AnnotatedGraph.PROB, NodeFactory.createLiteralDT(probability.toString(), XSDDatatype.XSDdouble)));
        });
        String previous = System.getProperty("probmat.planEval");
        String previousGuard = System.getProperty("probmat.guardEval");
        String previousLineage = System.getProperty("probmat.guardedLineage");
        try {
            System.setProperty("probmat.planEval", directPlans ? "direct" : "sparql");
            System.setProperty("probmat.guardEval", directPlans ? "index" : "sparql");
            System.setProperty("probmat.guardedLineage", directPlans ? "rewriting" : "recorded");
            ProbMatEngine engine = new ProbMatEngine(plans.get(instance.family()), AnnotatedGraph.of(graph, AnnotatedGraph.PROB), rules.get(instance.family()));
            String context = instance + ", annotations=" + (directTerms ? "B" : "A") + ", direct=" + directPlans;
            assertEquals(truth.prCons(), engine.consistency(), 1e-9, context);
            for (var fact : truth.facts().values()) {
                assertEquals(fact.pr(), engine.probability(fact.triple()), 1e-9, context + " " + fact.triple());
                var conditional = engine.conditionalProbability(fact.triple());
                if (fact.prCond() == null) assertTrue(conditional.isEmpty(), context);
                else assertEquals(fact.prCond(), conditional.orElseThrow(), 1e-9, context + " conditional " + fact.triple());
            }
        } finally {
            restore("probmat.planEval", previous);
            restore("probmat.guardEval", previousGuard);
            restore("probmat.guardedLineage", previousLineage);
            graph.close();
        }
    }
    private static void restore(String name, String value) { if (value == null) System.clearProperty(name); else System.setProperty(name, value); }
    private static Atom atom(JsonValue value) {
        JsonArray pair = value.getAsArray();
        List<String> terms = new ArrayList<>();
        pair.get(1).getAsArray().forEach(t -> terms.add(t.getAsString().value()));
        return new Atom(pair.get(0).getAsString().value(), terms);
    }
    private static Set<Atom> ruleQuery(RuleSpec rule) {
        List<Atom> atoms = new ArrayList<>(rule.body());
        atoms.add(new Atom("head:" + rule.head().relation(), rule.head().terms()));
        return cq(atoms.stream().map(a -> a.map(t -> t.startsWith("#") ? t : "?" + t)).toList());
    }
    private static boolean equivalent(Set<Atom> a, Set<Atom> b) {
        var budget = new QueryRewriter.Budget(2_000_000);
        return QueryRewriter.hom(a, b, false, budget) && QueryRewriter.hom(b, a, false, budget);
    }
}
