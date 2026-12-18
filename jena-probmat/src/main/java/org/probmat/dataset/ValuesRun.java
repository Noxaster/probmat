package org.probmat.dataset;

import java.io.BufferedWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.prob.NotComputed;

/**
 * One fresh-JVM measurement of the marginal of every materialized fact, with the values as the only output besides
 * the result.
 * <pre>
 *   ValuesRun &lt;input-dir&gt; &lt;plans-dir&gt; &lt;new-output-dir&gt; &lt;plans|lineage&gt; &lt;A|B&gt;
 * </pre>
 * The input and plan directories are those of {@link BenchmarkRun}: A reads input-dir/abox.ttl, B reads
 * input-dir/events.jsonl, and the rules are plans-dir/rules.jena of a verified plan bundle. The run loads the input,
 * builds the engine, and computes Pr(f) of every fact of the materialized graph whose relation has a plan, as
 * {@code BenchmarkRun} does for the scope all without a limit. It writes no provenance bundle and no Turtle file and
 * computes neither Pr(cons) nor conditional probabilities.
 *
 * <h2>Output</h2>
 * values.jsonl has one fact per line in the order of its N-Triples text: {"fact": "&lt;s&gt; &lt;p&gt; &lt;o&gt; .",
 * "pr": v}, with null for a fact whose marginal was not computed. This is the form in which
 * {@code org.probmat.controls.CombinationRun} writes the scores of max and noisy-or. result.json gives the mode, the
 * annotation, the seconds of each phase (load_s, engine_s, marginal_s, write_s) and total_s, the counts of the
 * materialized facts, of the recorded firings and of the computed and not computed values, and the status: complete
 * when every value was computed, incomplete otherwise (exit 2).
 */
public final class ValuesRun {
    private ValuesRun() {}

    /** The protocol of result.json and values.jsonl. */
    public static final String PROTOCOL = "probmat-values";

    public static void main(String[] args) throws Exception {
        if (args.length != 5) throw new IllegalArgumentException(
                "Usage: ValuesRun <input> <plans> <new-output> <plans|lineage> <A|B>");
        Path input = Path.of(args[0]), planDir = Path.of(args[1]), output = Path.of(args[2]);
        String mode = args[3], annotation = args[4];
        if (!Set.of("plans", "lineage").contains(mode) || !Set.of("A", "B").contains(annotation))
            throw new IllegalArgumentException("Invalid settings");
        if (Files.exists(output)) throw new IllegalArgumentException("Output already exists");
        Files.createDirectories(output);
        System.setProperty("probmat.execution", mode);
        Map<String, Object> result = new LinkedHashMap<>();
        result.put("protocol", PROTOCOL);
        result.put("mode", mode);
        result.put("annotation", annotation);
        long started = System.nanoTime();
        try {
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
            List<Triple> facts = new ArrayList<>();
            var found = engine.graph().find();
            try {
                while (found.hasNext()) {
                    Triple fact = found.next();
                    if (engine.planFor(fact) != null) facts.add(fact);
                }
            } finally { found.close(); }
            double[] values = new double[facts.size()];
            int notComputed = 0;
            for (int i = 0; i < values.length; i++) {
                try {
                    double value = engine.probability(facts.get(i));
                    if (!Double.isFinite(value) || value < 0 || value > 1) throw new NotComputed("Invalid probability: " + value);
                    values[i] = value;
                } catch (NotComputed ex) {
                    values[i] = Double.NaN;
                    notComputed++;
                }
            }
            result.put("marginal_s", seconds(phase));
            result.put("facts", values.length);
            result.put("computed", values.length - notComputed);
            result.put("not_computed", notComputed);
            phase = System.nanoTime();
            write(facts, values, output.resolve("values.jsonl"));
            result.put("write_s", seconds(phase));
            result.put("values", "values.jsonl");
            result.put("status", notComputed == 0 ? "complete" : "incomplete");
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

    /** Writes the values, one fact per line in the order of the N-Triples text. */
    private static void write(List<Triple> facts, double[] values, Path file) throws Exception {
        String[] text = new String[values.length];
        Integer[] order = new Integer[values.length];
        for (int i = 0; i < values.length; i++) {
            text[i] = DatasetCheck.nt(facts.get(i));
            order[i] = i;
        }
        Arrays.sort(order, (a, b) -> text[a].compareTo(text[b]));
        try (BufferedWriter w = Files.newBufferedWriter(file, StandardCharsets.UTF_8, StandardOpenOption.CREATE_NEW)) {
            for (int i : order) {
                w.write("{\"fact\": ");
                w.write(quote(text[i]));
                w.write(", \"pr\": ");
                w.write(Double.isNaN(values[i]) ? "null" : Double.toString(values[i]));
                w.write("}\n");
            }
        }
    }

    /** A JSON string literal. */
    private static String quote(String s) {
        StringBuilder b = new StringBuilder(s.length() + 2).append('"');
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c == '"' || c == '\\') b.append('\\').append(c);
            else if (c < 0x20) b.append(String.format("\\u%04x", (int) c));
            else b.append(c);
        }
        return b.append('"').toString();
    }

    private static double seconds(long start) { return (System.nanoTime() - start) / 1e9; }
}
