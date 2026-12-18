package org.probmat.dataset;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.PriorityQueue;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonString;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.riot.out.NodeFmtLib;
import org.apache.jena.sparql.util.NodeFactoryExtra;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/** Validates prepared input files and optionally compares end-to-end A/B results. */
public final class DatasetCheck {
    private DatasetCheck() {}
    private record Candidate(Triple fact, String text) {}
    private record Selection(List<Triple> facts, int planned) {}

    public static void main(String[] args) throws Exception {
        if (args.length != 2 && args.length != 4) throw new IllegalArgumentException(
                "Usage: DatasetCheck <input-directory> <new-report.json> [<plans-directory> <max-facts>]");
        Path report = Path.of(args[1]);
        if (Files.exists(report)) throw new IllegalArgumentException("Report already exists: " + report);
        Map<String, Object> result = new LinkedHashMap<>();
        try {
            result.putAll(check(Path.of(args[0]), args.length == 4 ? Path.of(args[2]) : null,
                    args.length == 4 ? Integer.parseInt(args[3]) : 0));
        } catch (Exception ex) {
            result.put("status", "failed");
            result.put("error", ex.toString());
            Files.writeString(report, json(result), StandardOpenOption.CREATE_NEW);
            throw ex;
        }
        Files.writeString(report, json(result), StandardOpenOption.CREATE_NEW);
        System.out.println(json(result));
    }

    public static Map<String, Object> check(Path input, Path plansDirectory, int maxFacts) throws Exception {
        AnnotatedGraph a = AnnotatedGraph.read(input.resolve("abox.ttl").toUri().toString());
        AnnotatedGraph b = directTerms(input.resolve("events.jsonl"));
        Graph plain = RDFDataMgr.loadGraph(input.resolve("abox.nt").toUri().toString());
        try {
            require(a.probabilities().equals(b.probabilities()), "A/B probabilities differ");
            require(a.unannotated().isEmpty() && b.unannotated().isEmpty(), "An asserted fact has no annotation");
            require(a.annotationCounts().equals(List.of(a.probabilities().size(), 0)), "Input A is not reifier-only");
            require(b.annotationCounts().equals(List.of(0, b.probabilities().size())), "Input B is not direct-triple-term-only");
            require(plain.isIsomorphicWith(a.asserted()), "Plain and annotated ABoxes differ");
            Map<String, Object> result = new LinkedHashMap<>();
            result.put("status", "input_checked");
            result.put("asserted_facts", plain.size());
            result.put("uncertain_facts", a.uncertain().size());
            result.put("annotation_a", a.annotationCounts());
            result.put("annotation_b", b.annotationCounts());
            if (plansDirectory == null) return result;
            require(maxFacts > 0, "max-facts must be positive");
            PlanSet plans = PlanSet.read(plansDirectory);
            require(plans.verifiedBundle(), "A verified plan bundle is required");
            List<Rule> rules = Rule.parseRules(Files.readString(plansDirectory.resolve("rules.jena")));
            ProbMatEngine ea = new ProbMatEngine(plans, a, rules);
            ProbMatEngine eb = new ProbMatEngine(plans, b, rules);
            require(ea.graph().isIsomorphicWith(eb.graph()), "A/B materializations differ");
            double consistency = ea.consistency();
            same(consistency, eb.consistency(), "consistency");
            require(Double.isFinite(consistency), "Consistency probability was not computed");
            require(ea.consistent() == eb.consistent(), "Consistency status differs");
            result.put("pr_cons", finite(consistency));
            result.put("consistent", ea.consistent());
            result.put("log10_pr_cons", finite(ea.log10Consistency()));
            result.put("consistency_status", !ea.consistent() ? "zero" : consistency == 0 ? "underflow" : "positive");
            result.put("materialized_facts", ea.graph().size());
            result.put("recorded_firings_a", ea.recorder().log().firingCount());
            result.put("recorded_firings_b", eb.recorder().log().firingCount());
            result.put("timings_a", ea.timings());
            result.put("timings_b", eb.timings());
            Selection selection = select(ea, a, maxFacts);
            List<Triple> selected = selection.facts;
            List<Object> values = new ArrayList<>();
            for (Triple fact : selected) {
                double pa = ea.probability(fact), pb = eb.probability(fact);
                require(Double.isFinite(pa) && Double.isFinite(pb), "Probability was not computed: " + fact);
                same(pa, pb, nt(fact));
                OptionalDouble ca = ea.conditionalProbability(fact), cb = eb.conditionalProbability(fact);
                require(ca.isPresent() == cb.isPresent(), "Conditional result availability differs: " + fact);
                if (ca.isPresent()) same(ca.getAsDouble(), cb.getAsDouble(), "conditional " + nt(fact));
                if (ca.isPresent()) require(Double.isFinite(ca.getAsDouble()), "Conditional probability was not computed: " + fact);
                Map<String, Object> row = new LinkedHashMap<>();
                row.put("fact", nt(fact));
                row.put("plan", ea.planFor(fact).kind().name().toLowerCase(java.util.Locale.ROOT));
                row.put("origin", origin(a, fact));
                row.put("pr", finite(pa));
                row.put("pr_given_cons", ca.isPresent() ? finite(ca.getAsDouble()) : null);
                row.put("conditional_status", ca.isPresent() ? "computed" : "undefined_zero_consistency");
                values.add(row);
            }
            result.put("planned_facts", selection.planned);
            result.put("unplanned_facts", ea.graph().size() - selection.planned);
            result.put("checked_facts", values.size());
            result.put("probability_scan_complete", values.size() == selection.planned);
            result.put("selection", "round_robin_relation_origin_v1");
            result.put("values", values);
            result.put("status", values.size() == selection.planned ? "passed" : "checked_sample");
            return result;
        } finally { plain.close(); }
    }

    private static String origin(AnnotatedGraph input, Triple fact) {
        return !input.isAsserted(fact) ? "derived" : input.isCertain(fact) ? "asserted_certain" : "asserted_uncertain";
    }

    private static Selection select(ProbMatEngine engine, AnnotatedGraph input, int limit) {
        Map<String, PriorityQueue<Candidate>> groups = new java.util.TreeMap<>();
        Comparator<Candidate> order = Comparator.comparing(Candidate::text);
        int planned = 0;
        var facts = engine.graph().find();
        try {
            while (facts.hasNext()) {
                Triple fact = facts.next();
                var relation = engine.planFor(fact);
                if (relation == null) continue;
                planned++;
                String key = origin(input, fact) + ":" + relation.name();
                var group = groups.computeIfAbsent(key, k -> new PriorityQueue<>(order.reversed()));
                Candidate candidate = new Candidate(fact, nt(fact));
                if (group.size() < limit) group.add(candidate);
                else if (order.compare(candidate, group.peek()) < 0) { group.remove(); group.add(candidate); }
            }
        } finally { facts.close(); }
        if (planned <= limit) return new Selection(groups.values().stream().flatMap(java.util.Collection::stream)
                .sorted(order).map(Candidate::fact).toList(), planned);
        var lists = groups.values().stream().map(g -> g.stream().sorted(order).toList()).toList();
        List<Triple> chosen = new ArrayList<>(Math.min(limit, planned));
        for (int row = 0; chosen.size() < limit; row++) {
            for (var group : lists) if (row < group.size()) {
                chosen.add(group.get(row).fact);
                if (chosen.size() == limit) break;
            }
        }
        return new Selection(chosen, planned);
    }

    static AnnotatedGraph directTerms(Path events) throws Exception {
        Graph graph = GraphMemFactory.createDefaultGraph();
        try (var reader = Files.newBufferedReader(events)) {
            String line;
            while ((line = reader.readLine()) != null) {
                JsonObject row = JSON.parseAny(line).getAsObject();
                JsonArray terms = row.get("terms").getAsArray();
                require(terms.size() == 3, "An event needs three RDF terms");
                Triple fact = Triple.create(NodeFactoryExtra.parseNode(terms.get(0).getAsString().value()),
                        NodeFactoryExtra.parseNode(terms.get(1).getAsString().value()),
                        NodeFactoryExtra.parseNode(terms.get(2).getAsString().value()));
                graph.add(fact);
                graph.add(Triple.create(NodeFactory.createTripleTerm(fact), AnnotatedGraph.PROB,
                        NodeFactory.createLiteralByValue(row.get("probability").getAsNumber().value().doubleValue())));
            }
        }
        return AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
    }

    private static void same(double a, double b, String what) {
        require((Double.isNaN(a) && Double.isNaN(b)) || (Double.isFinite(a) && Double.isFinite(b)
                && Math.abs(a - b) <= 1e-12), "A/B result differs: " + what + ": " + a + " vs " + b);
    }

    private static Object finite(double value) { return Double.isFinite(value) ? value : null; }
    private static void require(boolean condition, String message) {
        if (!condition) throw new IllegalArgumentException(message);
    }
    static String nt(Triple t) {
        return NodeFmtLib.strNT(t.getSubject()) + " " + NodeFmtLib.strNT(t.getPredicate()) + " " + NodeFmtLib.strNT(t.getObject()) + " .";
    }
    static String json(Object value) { return JSON.toString(jsonValue(value)); }
    private static JsonValue jsonValue(Object value) {
        if (value instanceof Map<?, ?> map) {
            JsonObject object = new JsonObject();
            map.forEach((k, v) -> object.put(k.toString(), jsonValue(v)));
            return object;
        }
        if (value instanceof Iterable<?> items) {
            JsonArray array = new JsonArray();
            items.forEach(v -> array.add(jsonValue(v)));
            return array;
        }
        if (value instanceof String s) return new JsonString(s);
        return JSON.parseAny(value == null ? "null" : value.toString());
    }
}
