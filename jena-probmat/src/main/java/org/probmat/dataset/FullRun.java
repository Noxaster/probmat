package org.probmat.dataset;

import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.security.MessageDigest;
import java.util.HexFormat;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;
import java.util.TreeMap;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.riot.out.NodeFmtLib;
import org.apache.jena.sparql.util.NodeFactoryExtra;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.io.ProvenanceBundle;
import org.probmat.plan.PlanSet;
import org.probmat.prob.EvaluationDeadline;
import org.probmat.prob.Dnf;
import org.probmat.prob.ExternalCounter;
import org.probmat.prob.LineageCnf;
import org.probmat.prob.NotComputed;

/**
 * Complete fact inventory and a supervised, single-threaded probability worker.
 * <p>
 * Three system properties change the evaluation or add output. With -Dprobmat.fullrun.counter=true the engine runs in lineage mode and every probability, Pr(cons) and every conditional probability is a
 * weighted model count of the lineage by the external counter ({@link ExternalCounter}, as in the counter mode of
 * {@link BenchmarkRun}); the route of every fact is then external_d4. -Dprobmat.statsFile=path writes the engine's
 * timings, switches, closure and counter statistics, the live-heap peak after garbage collection and the route counts
 * of the facts this process evaluated to that path (with the process id inserted before the extension, so that the
 * workers of one run do not overwrite each other). -Dprobmat.reportLineageSize=true adds the number of terms and
 * variables of the lineage DNF to every answer of a lineage-based route, computed after the timed evaluation.
 * <p>
 * Two further properties serve the joint probabilities of several facts. -Dprobmat.reportLineage=true adds the
 * lineage of every uncertain fact to its answer, with the certain triples set to true, as a list of clauses, each a
 * sorted list of event ids; the id of an
 * event is the first {@value #EVENT_ID_LENGTH} hexadecimal digits of the SHA-256 of its N-Triples statement (the
 * prefix of the id that an answer for that triple carries). A lineage of more than -Dprobmat.reportLineageTerms
 * clauses (default {@value #DEFAULT_LINEAGE_TERMS}) is not written; the answer then has lineage_terms instead.
 * -Dprobmat.reportBounds=true adds sound bounds (pr_lower, pr_upper, bounds_method) to an answer whose exact value was
 * not computed, from {@link ProbMatEngine#estimate}. Such an answer keeps the status not_computed.
 */
public final class FullRun {
    private FullRun() {}

    /** What the worker holds for every fact. */
    private record Context(boolean counter, Dnf conflicts, double consistency, boolean consistent, boolean lineageSize,
                           boolean lineage, boolean bounds) {}

    static final int EVENT_ID_LENGTH = 16;
    static final int DEFAULT_LINEAGE_TERMS = 10_000;

    static final Set<String> LINEAGE_ROUTES = Set.of("lineage", "lineage_control", "guarded_lineage", "closure_lineage",
            "unplanned_lineage", "external_d4");

    public static void main(String[] args) throws Exception {
        if (args.length != 5) throw new IllegalArgumentException(
                "Usage: FullRun <input> <plans> <A|B> <inventory|worker> <output|fact-seconds>");
        Path input = Path.of(args[0]), bundle = Path.of(args[1]);
        if (!List.of("A", "B").contains(args[2]) || !List.of("inventory", "worker").contains(args[3]))
            throw new IllegalArgumentException("Invalid full-run mode");
        boolean counter = Boolean.getBoolean("probmat.fullrun.counter");
        if (counter) {
            System.setProperty("probmat.execution", "lineage");
            if (!ExternalCounter.available()) throw new IllegalArgumentException("Requested counter is unavailable");
        }
        boolean lineageSize = Boolean.getBoolean("probmat.reportLineageSize");
        boolean lineage = Boolean.getBoolean("probmat.reportLineage");
        boolean bounds = Boolean.getBoolean("probmat.reportBounds");
        if (counter && bounds) throw new IllegalArgumentException("The counter mode reports no bounds");
        HeapPeak.install();
        PlanSet plans = PlanSet.read(bundle);
        if (!plans.verifiedBundle()) throw new IllegalArgumentException("A verified bundle is required");
        AnnotatedGraph abox = args[2].equals("A") ? AnnotatedGraph.read(input.resolve("abox.ttl").toUri().toString())
                : DatasetCheck.directTerms(input.resolve("events.jsonl"));
        long start = System.nanoTime();
        ProbMatEngine engine = new ProbMatEngine(plans, abox, Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
        double engineSeconds = (System.nanoTime() - start) / 1e9;
        Map<String, Long> routes = new TreeMap<>();
        Map<String, Object> stats = new LinkedHashMap<>();
        stats.put("stage", args[3]);
        stats.put("engine_s", engineSeconds);
        if (args[3].equals("inventory")) {
            Path output = Path.of(args[4]);
            try {
                inventory(engine, output, counter);
                long exported = System.nanoTime();
                ProvenanceBundle.write(bundle, abox, engine, output.resolve("provenance"));
                Files.writeString(output.resolve("provenance-result.json"), DatasetCheck.json(Map.of(
                        "provenance", "provenance/snapshot.json", "provenance_s", (System.nanoTime() - exported) / 1e9)),
                        StandardOpenOption.CREATE_NEW);
            } finally {
                writeStats(engine, stats, routes, counter, start);
            }
            return;
        }
        double seconds = Double.parseDouble(args[4]);
        Triple bottom = Triple.create(ProbMatEngine.bottomNode(plans), ProbMatEngine.bottomNode(plans), ProbMatEngine.bottomNode(plans));
        double consistency;
        boolean consistent;
        Dnf conflicts = null;
        try (var deadline = EvaluationDeadline.after(seconds)) {
            if (counter) {
                conflicts = engine.graph().contains(bottom) ? engine.lineageDnf(bottom) : null;
                consistent = !certainConflict(conflicts, engine);
                OptionalDouble c = count(null, conflicts, engine);
                if (c.isEmpty()) throw new NotComputed("External consistency count unavailable");
                consistency = c.getAsDouble();
                stats.put("consistency_counter_s", (System.nanoTime() - start) / 1e9 - engineSeconds);
            } else {
                consistency = engine.consistency();
                consistent = engine.consistent();
            }
            valid(consistency);
        }
        Context context = new Context(counter, conflicts, consistency, consistent, lineageSize, lineage, bounds);
        emit(Map.of("event", "ready", "materialized_facts", engine.graph().size(),
                "pr_cons", consistency, "consistent", consistent, "engine_s", engineSeconds,
                "switches", engine.switches(), "counter_backend", counter ? ExternalCounter.backend() : "internal"));
        long evaluated = 0;
        try (var reader = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8))) {
            String line;
            while ((line = reader.readLine()) != null) {
                JsonObject request = JSON.parseAny(line).getAsObject();
                var terms = request.get("terms").getAsArray();
                Triple fact = Triple.create(NodeFactoryExtra.parseNode(terms.get(0).getAsString().value()),
                        NodeFactoryExtra.parseNode(terms.get(1).getAsString().value()),
                        NodeFactoryExtra.parseNode(terms.get(2).getAsString().value()));
                if (!id(fact).equals(request.get("id").getAsString().value()) || !engine.graph().contains(fact))
                    throw new IllegalArgumentException("Target does not match this materialization");
                Map<String, Object> row = evaluate(engine, fact, context, seconds);
                routes.merge(row.get("route") + ":" + row.get("status"), 1L, Long::sum);
                evaluated++;
                emit(row);
            }
        } finally {
            stats.put("facts_evaluated", evaluated);
            stats.put("pr_cons", consistency);
            stats.put("consistent", consistent);
            writeStats(engine, stats, routes, counter, start);
        }
    }

    static Map<String, Object> descriptor(ProbMatEngine engine, Triple fact) throws Exception {
        var relation = engine.planFor(fact);
        Map<String, Object> row = new LinkedHashMap<>();
        row.put("id", id(fact));
        row.put("fact", DatasetCheck.nt(fact));
        row.put("terms", List.of(NodeFmtLib.strNT(fact.getSubject()), NodeFmtLib.strNT(fact.getPredicate()), NodeFmtLib.strNT(fact.getObject())));
        row.put("relation", relation == null ? "unplanned" : relation.name());
        row.put("plan", relation == null ? "unplanned" : relation.kind().name().toLowerCase(Locale.ROOT));
        row.put("certain", engine.certainFact(fact));
        var relationNode = org.apache.jena.vocabulary.RDF.type.asNode().equals(fact.getPredicate())
                ? fact.getObject() : fact.getPredicate();
        row.put("internal", relationNode.isURI() && relationNode.getURI().startsWith("urn:probmat:internal:"));
        return row;
    }

    /** The route the worker will take: certain facts first, the external counter in counter mode, else the engine's. */
    static String route(ProbMatEngine engine, Triple fact, boolean counter) {
        if (engine.certainFact(fact)) return "certain";
        if (counter) return "external_" + ExternalCounter.backend();
        return engine.planFor(fact) == null ? "unplanned_lineage" : engine.route(fact);
    }

    static void inventory(ProbMatEngine engine, Path output) throws Exception {
        inventory(engine, output, false);
    }

    /** The internal evaluation without the external counter and the statistics file, as the tests call it. */
    static Map<String, Object> evaluate(ProbMatEngine engine, Triple fact, double consistency, boolean consistent,
                                      double seconds) throws Exception {
        return evaluate(engine, fact, new Context(false, null, consistency, consistent, false, false, false), seconds);
    }

    /** The internal evaluation with the lineage and the bounds in the answer, as the tests call it. */
    static Map<String, Object> evaluateWithLineageAndBounds(ProbMatEngine engine, Triple fact, double consistency,
                                                          boolean consistent, double seconds) throws Exception {
        return evaluate(engine, fact, new Context(false, null, consistency, consistent, false, true, true), seconds);
    }

    static void inventory(ProbMatEngine engine, Path output, boolean counter) throws Exception {
        Files.createDirectory(output);
        Map<String, Long> counts = new java.util.TreeMap<>();
        long count = 0;
        try (var writer = Files.newBufferedWriter(output.resolve("targets.jsonl"), StandardOpenOption.CREATE_NEW)) {
            var facts = engine.graph().find();
            try {
                while (facts.hasNext()) {
                    Triple fact = facts.next();
                    Map<String, Object> row = descriptor(engine, fact);
                    // The route needs no probability: a guarded fact is fast or lineage by its guard alone.
                    row.put("route", route(engine, fact, counter));
                    counts.merge(row.get("relation") + ":" + row.get("certain"), 1L, Long::sum);
                    writer.write(compact(row));
                    writer.newLine();
                    count++;
                }
            } finally { facts.close(); }
        }
        if (count != engine.graph().size()) throw new IllegalStateException("Inventory count differs from graph size");
        Files.writeString(output.resolve("inventory.json"), DatasetCheck.json(Map.of("facts", count, "relations", counts)), StandardOpenOption.CREATE_NEW);
    }

    static Map<String, Object> evaluate(ProbMatEngine engine, Triple fact, Context context, double seconds) throws Exception {
        Map<String, Object> row = descriptor(engine, fact);
        long start = System.nanoTime();
        try (var deadline = EvaluationDeadline.after(seconds)) {
            boolean certain = engine.certainFact(fact);
            Dnf unplanned = null;
            if (!certain && engine.planFor(fact) == null) {
                int id = engine.recorder().dictionary().lookup(fact);
                if (id < 0 || engine.recorder().log().derivationCount(id) == 0)
                    throw new NotComputed("No recorded proof or probability plan for this materialized fact");
                unplanned = engine.lineageDnf(fact);
            }
            double p;
            Dnf query = null;
            if (certain) p = 1;
            else if (context.counter()) {
                query = engine.lineageDnf(fact);
                OptionalDouble c = count(query, null, engine);
                if (c.isEmpty()) throw new NotComputed("External marginal count unavailable");
                p = c.getAsDouble();
            } else p = unplanned == null ? engine.probability(fact) : engine.probability(unplanned);
            EvaluationDeadline.check();
            valid(p);
            row.put("pr", p);
            Double conditional = null;
            if (context.consistent()) {
                if (context.consistency() == 0) throw new NotComputed("Consistency probability underflow");
                if (certain) conditional = 1.0;
                else if (context.counter()) {
                    if (context.conflicts() == null) conditional = p;
                    else {
                        OptionalDouble joint = count(query, context.conflicts(), engine);
                        if (joint.isEmpty()) throw new NotComputed("External joint count unavailable");
                        double value = joint.getAsDouble() / context.consistency();
                        if (!Double.isFinite(value) || value < -1e-12 || value > 1 + 1e-12) throw new NotComputed("Invalid conditional count ratio");
                        conditional = Math.max(0, Math.min(1, value));
                    }
                } else if (unplanned == null) conditional = engine.conditionalProbability(fact).orElseThrow();
                else {
                    var clauses = new java.util.ArrayList<java.util.Set<Triple>>();
                    for (var term : unplanned.terms()) {
                        var clause = new java.util.HashSet<Triple>();
                        for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) clause.add(unplanned.variables().get(v));
                        clauses.add(clause);
                    }
                    conditional = engine.conditionalProbability(clauses, () -> p).orElseThrow();
                }
                valid(conditional);
            }
            EvaluationDeadline.check();
            row.put("pr_given_cons", conditional);
            row.put("conditional_status", context.consistent() ? "computed" : "undefined_zero_consistency");
            row.put("status", "computed");
        } catch (EvaluationDeadline.Expired ex) {
            row.put("status", "not_computed");
            row.put("failure_class", "fact_timeout");
            row.put("reason", ex.getMessage());
        } catch (NotComputed ex) {
            row.put("status", "not_computed");
            row.put("failure_class", "calculation_limit");
            row.put("reason", ex.getMessage());
        }
        if (context.bounds() && "not_computed".equals(row.get("status"))) bounds(engine, fact, row, seconds);
        String route = route(engine, fact, context.counter());
        row.put("route", route);
        row.put("elapsed_s", (System.nanoTime() - start) / 1e9);
        if (context.lineage() && !engine.certainFact(fact)) lineage(engine, fact, row, seconds);
        if (context.lineageSize() && LINEAGE_ROUTES.contains(route) && !engine.certainFact(fact)) {
            try {
                Dnf d = engine.lineageDnf(fact);
                row.put("lineage_terms", d.terms().size());
                row.put("lineage_vars", d.variables().size());
            } catch (RuntimeException ex) {
                row.put("lineage_terms", null);
            }
        }
        return row;
    }

    /** Sound bounds for a fact whose exact value was not computed, within a deadline of its own. */
    private static void bounds(ProbMatEngine engine, Triple fact, Map<String, Object> row, double seconds) {
        try (var deadline = EvaluationDeadline.after(seconds)) {
            if (engine.planFor(fact) == null) throw new NotComputed("No probability plan for this fact");
            org.probmat.prob.Estimate estimate = engine.estimate(fact);
            EvaluationDeadline.check();
            double lower = estimate.lower(), upper = estimate.upper();
            if (!(lower >= -1e-12 && upper <= 1 + 1e-12 && lower <= upper + 1e-12)) throw new NotComputed("Invalid bounds");
            row.put("pr_lower", Math.max(0, lower));
            row.put("pr_upper", Math.min(1, upper));
            row.put("bounds_method", estimate.method().name().toLowerCase(Locale.ROOT));
        } catch (EvaluationDeadline.Expired | NotComputed ex) {
            row.put("bounds_failure", ex.getMessage());
        }
    }

    /**
     * The lineage of an uncertain fact as sorted clauses of event ids, within a deadline of its own. Certain triples
     * are set to true and the clauses minimized, whatever plan recorded them: a certain triple holds in every world.
     */
    private static void lineage(ProbMatEngine engine, Triple fact, Map<String, Object> row, double seconds) throws Exception {
        int limit = Integer.getInteger("probmat.reportLineageTerms", DEFAULT_LINEAGE_TERMS);
        try (var deadline = EvaluationDeadline.after(seconds)) {
            Dnf recorded = engine.lineageDnf(fact);
            java.util.List<java.util.BitSet> uncertain = new java.util.ArrayList<>();
            for (var term : recorded.terms()) {
                java.util.BitSet kept = (java.util.BitSet) term.clone();
                for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
                    if (engine.eventProbability(recorded.variables().get(v)) == 1) kept.clear(v);
                }
                uncertain.add(kept);
            }
            Dnf d = Dnf.of(recorded.variables(), uncertain);
            if (d.terms().size() > limit) {
                row.put("lineage", null);
                row.put("lineage_terms", d.terms().size());
                return;
            }
            String[] ids = new String[d.variables().size()];
            java.util.List<List<String>> clauses = new java.util.ArrayList<>();
            for (var term : d.terms()) {
                java.util.List<String> clause = new java.util.ArrayList<>();
                for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
                    if (ids[v] == null) ids[v] = id(d.variables().get(v)).substring(0, EVENT_ID_LENGTH);
                    clause.add(ids[v]);
                }
                java.util.Collections.sort(clause);
                clauses.add(clause);
            }
            clauses.sort(java.util.Comparator.comparing(clause -> String.join(" ", clause)));
            row.put("lineage", clauses);
        } catch (EvaluationDeadline.Expired | NotComputed | UnsupportedOperationException ex) {
            row.put("lineage", null);
            row.put("lineage_failure", String.valueOf(ex.getMessage()));
        }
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

    /** The engine's records of this process, to -Dprobmat.statsFile with the process id before the extension. */
    static void writeStats(ProbMatEngine engine, Map<String, Object> stats, Map<String, Long> routes, boolean counter, long start) {
        String file = System.getProperty("probmat.statsFile");
        if (file == null) return;
        try {
            stats.put("total_s", (System.nanoTime() - start) / 1e9);
            stats.put("switches", engine.switches());
            stats.put("counter_backend", counter ? ExternalCounter.backend() : "internal");
            stats.put("engine_timings", engine.timings());
            stats.put("closure_profile", engine.closureProfile());
            stats.put("estimate_profile", engine.estimateProfile());
            long[] recorded = engine.recordedCounts();
            stats.put("recorded_firings", recorded[0]);
            stats.put("recorded_triples", recorded[1]);
            stats.put("skipped_by_closure", engine.skippedByClosure());
            stats.put("closure_filter_off", engine.closureFilterOff());
            stats.put("closure_lineages_not_computed", engine.closureLineagesNotComputed());
            stats.put("closure_lineage_failures", engine.closureLineageFailures());
            stats.put("lineages_capped", engine.lineagesCapped());
            stats.put("materialized_facts", engine.graph().size());
            stats.put("routes", routes);
            stats.put("heap_peak_after_gc_mb", HeapPeak.peakAfterGcBytes() / 1048576.0);
            stats.put("heap_max_mb", Runtime.getRuntime().maxMemory() / 1048576.0);
            try {
                var conflicts = engine.conflicts();
                stats.put("conflict_components", conflicts.size());
                stats.put("conflict_components_split", conflicts.split());
                stats.put("conflict_component_sizes", conflicts.sizeHistogram().toString());
            } catch (RuntimeException ex) {
                stats.put("conflict_components_error", ex.toString());
            }
            Path path = Path.of(file);
            String name = path.getFileName().toString();
            int dot = name.lastIndexOf('.');
            String withPid = (dot < 0 ? name : name.substring(0, dot)) + "." + ProcessHandle.current().pid()
                    + (dot < 0 ? "" : name.substring(dot));
            Path target = path.getParent() == null ? Path.of(withPid) : path.getParent().resolve(withPid);
            Files.writeString(target, DatasetCheck.json(stats), StandardOpenOption.CREATE_NEW);
        } catch (Exception ex) {
            System.err.println("stats file not written: " + ex);
        }
    }

    private static void valid(double value) {
        if (!Double.isFinite(value) || value < 0 || value > 1) throw new NotComputed("Invalid probability");
    }

    private static String id(Triple fact) throws Exception {
        return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(DatasetCheck.nt(fact).getBytes(StandardCharsets.UTF_8)));
    }

    private static String compact(Map<String, Object> row) { return DatasetCheck.json(row).replace("\n", " ").replace("\r", " "); }
    private static void emit(Map<String, Object> row) { System.out.println("PROBMAT " + compact(row)); System.out.flush(); }
}
