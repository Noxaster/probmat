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
import java.util.Set;
import java.util.TreeMap;

import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.io.MaterializedTurtle;
import org.probmat.io.ProvenanceBundle;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Dnf;
import org.probmat.prob.ExternalCounter;
import org.probmat.prob.LineageCnf;
import org.probmat.prob.NotComputed;

/** One fresh-JVM measurement; input validation and planning run separately. */
public final class BenchmarkRun {
    private BenchmarkRun() {}
    private record Candidate(Triple fact, String text) {}
    private record Selection(List<Triple> facts, long eligible) {}

    public static void main(String[] args) throws Exception {
        if (args.length != 7) throw new IllegalArgumentException(
                "Usage: BenchmarkRun <input> <plans> <output> <plans|lineage|counter> <max-facts> <all|uncertain> <A|B>");
        Path input = Path.of(args[0]), planDir = Path.of(args[1]), output = Path.of(args[2]);
        String mode = args[3], scope = args[5], annotation = args[6];
        int limit = Integer.parseInt(args[4]);
        if (!Set.of("plans", "lineage", "counter").contains(mode) || !Set.of("all", "uncertain").contains(scope)
                || !Set.of("A", "B").contains(annotation) || limit <= 0) throw new IllegalArgumentException("Invalid benchmark settings");
        Files.createDirectories(output);
        if (Files.exists(output.resolve("result.json")) || Files.exists(output.resolve("values.jsonl"))
                || Files.exists(output.resolve("provenance")) || Files.exists(output.resolve("materialized.ttl")))
            throw new IllegalArgumentException("Output already exists");
        System.setProperty("probmat.execution", mode.equals("plans") ? "plans" : "lineage");
        boolean external = mode.equals("counter");
        Map<String, Object> result = new LinkedHashMap<>();
        result.put("protocol", external ? "probmat-positive-wmc" : "probmat-pipeline");
        result.put("mode", mode);
        result.put("annotation", annotation);
        result.put("scope", scope);
        result.put("counter_backend", external ? ExternalCounter.backend() : "internal");
        result.put("max_facts", limit);
        long started = System.nanoTime();
        try {
            if (external && !ExternalCounter.available()) throw new IllegalArgumentException("Requested counter is unavailable");
            long phase = System.nanoTime();
            PlanSet plans = PlanSet.read(planDir);
            if (!plans.verifiedBundle()) throw new IllegalArgumentException("A verified plan bundle is required");
            AnnotatedGraph abox = annotation.equals("A") ? AnnotatedGraph.read(input.resolve("abox.ttl").toUri().toString())
                    : DatasetCheck.directTerms(input.resolve("events.jsonl"));
            List<Rule> rules = Rule.parseRules(Files.readString(planDir.resolve("rules.jena")));
            result.put("load_s", seconds(phase));
            phase = System.nanoTime();
            ProbMatEngine engine = new ProbMatEngine(plans, abox, rules);
            result.put("engine_s", seconds(phase));
            result.put("materialized_facts", engine.graph().size());
            result.put("recorded_firings", engine.recorder().log().firingCount());
            result.put("engine_timings", engine.timings());
            phase = System.nanoTime();
            ProvenanceBundle.write(planDir, abox, engine, output.resolve("provenance"));
            result.put("provenance_s", seconds(phase));
            result.put("provenance", "provenance/snapshot.json");
            phase = System.nanoTime();
            Selection selection = select(engine, abox, scope, limit);
            result.put("selection_s", seconds(phase));
            result.put("selection", "round_robin_relation_origin_lexical_v1");
            result.put("eligible_facts", selection.eligible);
            result.put("selected_facts", selection.facts.size());
            result.put("selection_complete", selection.eligible == selection.facts.size());
            phase = System.nanoTime();
            Triple bottom = Triple.create(ProbMatEngine.bottomNode(plans), ProbMatEngine.bottomNode(plans), ProbMatEngine.bottomNode(plans));
            Dnf conflicts = null;
            OptionalDouble consistency;
            boolean zeroConsistency = false;
            try {
                conflicts = external && engine.graph().contains(bottom) ? engine.lineageDnf(bottom) : null;
                consistency = external ? count(null, conflicts, engine) : OptionalDouble.of(engine.consistency());
                zeroConsistency = external ? certainConflict(conflicts, engine) : !engine.consistent();
                if (consistency.isPresent()) checkProbability(consistency.getAsDouble());
            } catch (NotComputed ex) {
                consistency = OptionalDouble.empty();
                result.put("consistency_error", ex.getMessage());
            }
            result.put("consistency_s", seconds(phase));
            result.put("pr_cons", consistency.isPresent() ? consistency.getAsDouble() : null);
            result.put("consistency_status", consistency.isEmpty() ? "not_computed" : zeroConsistency ? "zero" : consistency.getAsDouble() == 0 ? "underflow" : "positive");
            Map<String, Integer> routes = new TreeMap<>();
            int computed = 0, incomplete = 0;
            double marginalSeconds = 0, conditionalSeconds = 0;
            try (var values = Files.newBufferedWriter(output.resolve("values.jsonl"), StandardOpenOption.CREATE_NEW)) {
                for (Triple fact : selection.facts) {
                    Map<String, Object> row = new LinkedHashMap<>();
                    row.put("fact", DatasetCheck.nt(fact));
                    row.put("plan", engine.planFor(fact).kind().name().toLowerCase(java.util.Locale.ROOT));
                    try {
                        phase = System.nanoTime();
                        Dnf query;
                        OptionalDouble probability;
                        try {
                            query = external ? engine.lineageDnf(fact) : null;
                            probability = external ? count(query, null, engine) : OptionalDouble.of(engine.probability(fact));
                        } finally { marginalSeconds += seconds(phase); }
                        if (probability.isEmpty()) throw new NotComputed("External marginal count unavailable");
                        checkProbability(probability.getAsDouble());
                        row.put("pr", probability.getAsDouble());
                        phase = System.nanoTime();
                        OptionalDouble conditional;
                        try {
                            if (!external) conditional = engine.conditionalProbability(fact);
                            else if (consistency.isEmpty()) throw new NotComputed("External consistency count unavailable");
                            else if (zeroConsistency) conditional = OptionalDouble.empty();
                            else if (consistency.getAsDouble() == 0) throw new NotComputed("External consistency count underflow");
                            else if (conflicts == null) conditional = probability;
                            else {
                                OptionalDouble joint = count(query, conflicts, engine);
                                if (joint.isEmpty()) throw new NotComputed("External joint count unavailable");
                                double value = joint.getAsDouble() / consistency.getAsDouble();
                                if (!Double.isFinite(value) || value < -1e-12 || value > 1 + 1e-12) throw new NotComputed("Invalid conditional count ratio");
                                conditional = OptionalDouble.of(Math.max(0, Math.min(1, value)));
                            }
                        } finally { conditionalSeconds += seconds(phase); }
                        if (conditional.isPresent()) checkProbability(conditional.getAsDouble());
                        row.put("pr_given_cons", conditional.isPresent() ? conditional.getAsDouble() : null);
                        row.put("conditional_status", conditional.isPresent() ? "computed" : "undefined_zero_consistency");
                        row.put("status", "computed");
                        computed++;
                    } catch (NotComputed ex) {
                        row.put("status", "not_computed");
                        row.put("reason", ex.getMessage());
                        incomplete++;
                    }
                    String route = external ? "external_" + ExternalCounter.backend() : engine.route(fact);
                    row.put("route", route);
                    routes.merge(route, 1, Integer::sum);
                    values.write(DatasetCheck.json(row).replace("\n", " ").replace("\r", " "));
                    values.newLine();
                }
            }
            result.put("marginal_s", marginalSeconds);
            result.put("conditional_s", conditionalSeconds);
            result.put("computed", computed);
            result.put("not_computed", incomplete);
            result.put("routes", routes);
            result.put("counter", ExternalCounter.statistics());
            phase = System.nanoTime();
            try {
                var turtle = MaterializedTurtle.write(plans, abox, engine, output.resolve("materialized.ttl"));
                result.put("turtle", "materialized.ttl");
                result.put("turtle_status", "complete");
                result.put("turtle_facts", turtle.facts());
                result.put("turtle_proofs", turtle.proofs());
            } catch (NotComputed ex) {
                result.put("turtle_status", "not_computed");
                result.put("turtle_error", ex.getMessage());
            }
            result.put("turtle_s", seconds(phase));
            result.put("status", incomplete == 0 && consistency.isPresent() ? "complete" : "incomplete");
        } catch (Exception ex) {
            result.put("status", "failed");
            result.put("error", ex.toString());
            throw ex;
        } finally {
            result.put("total_s", seconds(started));
            Files.writeString(output.resolve("result.json"), DatasetCheck.json(result), StandardOpenOption.CREATE_NEW);
            System.out.println(DatasetCheck.json(result));
        }
        if (!result.get("status").equals("complete")) System.exit(2);
    }

    private static OptionalDouble count(Dnf query, Dnf conflicts, ProbMatEngine engine) {
        if (query != null && query.terms().isEmpty()) return OptionalDouble.of(0);
        if (conflicts != null && conflicts.terms().stream().anyMatch(java.util.BitSet::isEmpty)) return OptionalDouble.of(0);
        if (query != null && query.terms().stream().anyMatch(java.util.BitSet::isEmpty)) query = null;
        if (conflicts != null && conflicts.terms().isEmpty()) conflicts = null;
        if (query == null && conflicts == null) return OptionalDouble.of(1);
        return ExternalCounter.count(LineageCnf.conjunction(query, conflicts, engine::eventProbability), false, ExternalCounter.callSeconds());
    }

    private static boolean certainConflict(Dnf conflicts, ProbMatEngine engine) {
        if (conflicts == null) return false;
        return conflicts.terms().stream().anyMatch(term -> term.stream()
                .allMatch(i -> engine.eventProbability(conflicts.variables().get(i)) == 1));
    }

    private static void checkProbability(double value) {
        if (!Double.isFinite(value) || value < 0 || value > 1) throw new NotComputed("Invalid probability: " + value);
    }

    private static Selection select(ProbMatEngine engine, AnnotatedGraph input, String scope, int limit) {
        Map<String, PriorityQueue<Candidate>> groups = new TreeMap<>();
        Comparator<Candidate> order = Comparator.comparing(Candidate::text);
        long eligible = 0;
        var facts = engine.graph().find();
        try {
            while (facts.hasNext()) {
                Triple fact = facts.next();
                var relation = engine.planFor(fact);
                if (relation == null || scope.equals("uncertain") && engine.certainFact(fact)) continue;
                eligible++;
                String origin = !input.isAsserted(fact) ? "derived" : input.isCertain(fact) ? "certain" : "uncertain";
                var queue = groups.computeIfAbsent(relation.name() + ":" + origin, k -> new PriorityQueue<>(order.reversed()));
                Candidate candidate = new Candidate(fact, DatasetCheck.nt(fact));
                if (queue.size() < limit) queue.add(candidate);
                else if (order.compare(candidate, queue.peek()) < 0) { queue.remove(); queue.add(candidate); }
            }
        } finally { facts.close(); }
        List<List<Candidate>> lists = groups.values().stream().map(q -> q.stream().sorted(order).toList()).toList();
        List<Triple> chosen = new ArrayList<>();
        for (int row = 0; chosen.size() < Math.min(eligible, limit); row++) {
            for (var group : lists) if (row < group.size() && chosen.size() < limit) chosen.add(group.get(row).fact);
        }
        return new Selection(chosen, eligible);
    }

    private static double seconds(long start) { return (System.nanoTime() - start) / 1e9; }
}
