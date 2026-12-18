package org.probmat.controls;

import java.io.BufferedWriter;
import java.io.IOException;
import java.io.InputStream;
import java.lang.management.ManagementFactory;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashMap;
import java.util.HashSet;
import java.util.HexFormat;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.stream.Stream;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.BasicForwardRuleInfGraph;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.riot.out.NodeFmtLib;
import org.apache.jena.sparql.util.NodeFactoryExtra;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.probmat.closure.TransitiveMaterializer;
import org.probmat.dataset.HeapPeak;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.DerivationLog;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.lineage.TripleDictionary;
import org.probmat.plan.PlanSet;
import org.probmat.rete.FiringListener;

/**
 * Times materialization without probabilities, the recording of every rule firing, and scores propagated along the
 * derivations by a combination rule (max, noisy-or). One mode per JVM; it uses only the public interface of the
 * engine.
 * <pre>
 *   CombinationRun &lt;input-dir&gt; &lt;plans-dir&gt; &lt;new-output-dir&gt; &lt;A|B&gt; &lt;stock|plain|record|max|noisy-or&gt;
 * </pre>
 * The input and plan directories are those of {@code BenchmarkRun} and {@code FullRun}: A reads input-dir/abox.ttl (RDF
 * 1.2 reifiers), B reads input-dir/events.jsonl (one event per line, its terms and its probability), and the rules are
 * plans-dir/rules.jena, which must match the verified plan bundle. The output directory must not exist.
 *
 * <h2>Modes</h2>
 * <ul>
 * <li><b>stock</b>: Jena's own forward RETE engine with every rule of rules.jena, the transitive rules included: a
 * {@link GenericRuleReasoner} in {@link GenericRuleReasoner#FORWARD_RETE} mode binds the asserted graph, which is then
 * prepared.</li>
 * <li><b>plain</b>: the materialization of the engine, {@link TransitiveMaterializer} without a listener: the
 * transitive rules are taken out of RETE and their pairs come from the closure module.</li>
 * <li><b>record</b>: the same with a {@link LineageRecorder} over {@link LineageScope#all()}, which records every rule
 * firing, followed by the head index of the log ({@link LineageRecorder#freeze()}). No score is computed.</li>
 * <li><b>max</b>, <b>noisy-or</b>: record, then one score per materialized fact by the combination rule.</li>
 * </ul>
 *
 * <h2>The propagation</h2>
 * <ul>
 * <li>The facts are the triples of the materialization except those with the bottom predicate. base(f) is the
 * probability annotated on an asserted triple (1 for an asserted triple without annotation) and 0 for a triple that is
 * only derived.</li>
 * <li>The derivations D(f) of a fact are (i) its recorded rule firings, whose body is the instance of the triple
 * patterns of the rule body, and (ii) virtual derivations for the pairs of every transitive property P, which the
 * closure module computes outside RETE, as {@link NoisyOr#derivations} adds them: (x P y) and (y P z) derive (x P z),
 * and for a symmetric P (y P x) derives (x P y). A derivation whose body contains its head, or a triple that is not a
 * fact, is left out. A derivation is the set of its body triples, so the same body set counts once per head, whether a
 * rule firing or a virtual derivation found it, and a triple that occurs twice in a body counts once.</li>
 * <li>noisy-or: v is the least fixpoint of v(f) = 1 - (1 - base(f)) * prod over d in D(f) of (1 - prod over b in d of
 * v(b)).</li>
 * <li>max: v is the least fixpoint of v(f) = max(base(f), max over d in D(f) of prod over b in d of v(b)).</li>
 * <li>Certain facts: a fact that the asserted triples with probability 1 derive on their own scores 1 under both
 * rules, by induction along its derivation from them: every step has a body of facts that score 1. Such facts are found
 * by materializing the certain asserted triples alone with the same rules ({@link #certainFacts}); they get the score
 * 1 directly, and their derivations, virtual ones included, are not built. A certain body member of another
 * derivation is dropped from the stored body after the deduplication above, since its value is 1. This matters for
 * hierarchies whose edges are all certain, such as the up closure of the Gene Ontology: none of the decompositions
 * of its pairs into two pairs needs to be expanded. With -Dcombination.certainShortcut=false every fact is propagated
 * and every virtual derivation is built; the scores are the same, up to the tolerance of the iteration on cycles.</li>
 * <li>The iteration starts from 0 (1 for the certain facts) and works on compact int arrays with a work list: the
 * facts are visited first in an order in which, outside strongly connected components of the derivations, the body
 * facts of a fact come before it, so that an acyclic part is evaluated once per fact. A fact whose value changes by
 * at least eps (-Dcombination.eps, default 1e-12) puts the facts whose derivations read it back on the list; the
 * iteration stops when the list is empty (converged) or after -Dcombination.maxUpdates evaluations (default 10^9).
 * Both updates are monotone, so the values increase towards the least fixpoint; a value that reaches 1 is not
 * evaluated again. On cycles noisy-or tends to 1, for example on the two directions of a symmetric property.</li>
 * <li>The virtual derivations generated for the facts that are not certain, counted before deduplication, have a
 * limit, -Dcombination.maxVirtual (default 200,000,000). Beyond it nothing is thrown: result.json reports the status
 * virtual_cap_exceeded together with the times of the materialization and the recording.</li>
 * </ul>
 *
 * <h2>Output</h2>
 * result.json gives the mode, the identity of the input (the sha256 of input-dir/input.json and of the file read, and
 * of every file of the plan bundle), the seconds of each phase (load_s, materialize_s, freeze_s, certain_s,
 * derivations_s, propagate_s) and total_s from the start of the load to the end of the last phase (count_s and write_s
 * come after it and are not part of it), the counts of the asserted, certain, materialized facts, recorded firings and
 * derivations, how the propagation ended, the live heap peak after garbage collection ({@link HeapPeak}), the -Xmx of
 * the JVM and the relevant system properties. With -Dcombination.values=true the scores of max and noisy-or go to
 * values.jsonl, one fact per line in the order of its N-Triples text: {"fact": "&lt;s&gt; &lt;p&gt; &lt;o&gt; .",
 * "score": v}.
 */
public final class CombinationRun {
    private CombinationRun() {}

    /** The protocol of result.json. */
    public static final String PROTOCOL = "probmat-combination";

    /** The modes of the command line. */
    public static final List<String> MODES = List.of("stock", "plain", "record", "max", "noisy-or");

    private static final Node SAME_AS = NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs");
    private static final Node DIFFERENT_FROM = NodeFactory.createURI("http://www.w3.org/2002/07/owl#differentFrom");
    private static final Node NOTHING = NodeFactory.createURI("http://www.w3.org/2002/07/owl#Nothing");

    /** The two combination rules. */
    public enum Combination {
        MAX("max"), NOISY_OR("noisy-or");

        private final String mode;

        Combination(String mode) {
            this.mode = mode;
        }

        public String mode() {
            return mode;
        }

        /** The rule of a mode name, or null for the modes without scores. */
        public static Combination of(String mode) {
            for (Combination c : values()) {
                if (c.mode.equals(mode)) {
                    return c;
                }
            }
            return null;
        }
    }

    /**
     * The settings of a run. {@link #fromSystemProperties()} reads -Dcombination.eps, -Dcombination.maxUpdates,
     * -Dcombination.maxVirtual, -Dcombination.certainShortcut and -Dcombination.values.
     */
    public record Settings(double eps, long maxUpdates, long maxVirtual, boolean certainShortcut, boolean values) {
        public static final double DEFAULT_EPS = 1e-12;
        public static final long DEFAULT_MAX_UPDATES = 1_000_000_000L;
        public static final long DEFAULT_MAX_VIRTUAL = 200_000_000L;

        public Settings {
            if (!(eps > 0) || !Double.isFinite(eps)) {
                throw new IllegalArgumentException("combination.eps must be finite and positive");
            }
            if (maxUpdates <= 0) {
                throw new IllegalArgumentException("combination.maxUpdates must be positive");
            }
            if (maxVirtual < 0) {
                throw new IllegalArgumentException("combination.maxVirtual must not be negative");
            }
        }

        public static Settings defaults() {
            return new Settings(DEFAULT_EPS, DEFAULT_MAX_UPDATES, DEFAULT_MAX_VIRTUAL, true, false);
        }

        public static Settings fromSystemProperties() {
            return new Settings(Double.parseDouble(System.getProperty("combination.eps", Double.toString(DEFAULT_EPS))),
                    Long.parseLong(System.getProperty("combination.maxUpdates", Long.toString(DEFAULT_MAX_UPDATES))),
                    Long.parseLong(System.getProperty("combination.maxVirtual", Long.toString(DEFAULT_MAX_VIRTUAL))),
                    !"false".equals(System.getProperty("combination.certainShortcut")),
                    Boolean.getBoolean("combination.values"));
        }

        public Settings withMaxVirtual(long limit) {
            return new Settings(eps, maxUpdates, limit, certainShortcut, values);
        }

        public Settings withCertainShortcut(boolean on) {
            return new Settings(eps, maxUpdates, maxVirtual, on, values);
        }

        public Settings withValues(boolean on) {
            return new Settings(eps, maxUpdates, maxVirtual, certainShortcut, on);
        }

        public Settings withMaxUpdates(long limit) {
            return new Settings(eps, limit, maxVirtual, certainShortcut, values);
        }
    }

    /** What a run reads: the plan bundle, the annotated ABox, the rules of the bundle and the file of the ABox. */
    public record Input(PlanSet plans, AnnotatedGraph abox, List<Rule> rules, Node bottom, Path file) {}

    public static void main(String[] args) throws Exception {
        if (args.length != 5) {
            throw new IllegalArgumentException("Usage: CombinationRun <input-dir> <plans-dir> <new-output-dir> <A|B> "
                    + "<stock|plain|record|max|noisy-or>");
        }
        Map<String, Object> result = run(Path.of(args[0]), Path.of(args[1]), Path.of(args[2]), args[3], args[4],
                Settings.fromSystemProperties());
        System.out.println(json(result));
    }

    /**
     * One run: writes output/result.json, and output/values.jsonl when the settings ask for the values of a combination
     * rule. A failure is recorded in result.json with the status failed and thrown again.
     */
    public static Map<String, Object> run(Path inputDir, Path plansDir, Path output, String annotation, String mode,
                                          Settings settings) throws Exception {
        if (!List.of("A", "B").contains(annotation) || !MODES.contains(mode)) {
            throw new IllegalArgumentException("Expected A or B and one of " + MODES + ": " + annotation + " " + mode);
        }
        if (Files.exists(output)) {
            throw new IllegalArgumentException("Output already exists: " + output);
        }
        Files.createDirectories(output);
        HeapPeak.install();
        Combination combination = Combination.of(mode);
        Map<String, Object> result = new LinkedHashMap<>();
        result.put("protocol", PROTOCOL);
        result.put("mode", mode);
        result.put("annotation", annotation);
        result.put("status", "running");
        Map<String, Object> config = new LinkedHashMap<>();
        config.put("eps", settings.eps());
        config.put("max_updates", settings.maxUpdates());
        config.put("max_virtual", settings.maxVirtual());
        config.put("certain_shortcut", settings.certainShortcut());
        config.put("values", settings.values());
        result.put("settings", config);
        long started = System.nanoTime();
        Throwable failure = null;
        Input input = null;
        try {
            long phase = System.nanoTime();
            input = load(inputDir, plansDir, annotation);
            result.put("load_s", seconds(phase));
            result.put("asserted", input.abox().probabilities().size());
            result.put("asserted_certain", input.abox().certain().size());
            result.put("rules", input.rules().size());
            Node bottom = input.bottom();
            Graph materialization = null;
            Scores scores = null;
            Hypergraph graph = null;
            phase = System.nanoTime();
            if (mode.equals("stock")) {
                BasicForwardRuleInfGraph inf = stock(input.rules(), input.abox().asserted());
                result.put("materialize_s", seconds(phase));
                result.put("total_s", seconds(started));
                result.put("materializer", "org.apache.jena.reasoner.rulesys.GenericRuleReasoner in FORWARD_RETE mode, "
                        + "every rule of rules.jena");
                result.put("inf_graph_class", inf.getClass().getName());
                result.put("rules_fired", inf.getNRulesFired());
                materialization = inf;
            } else if (mode.equals("plain")) {
                TransitiveMaterializer tm = materializer(input.rules(), input.abox().asserted(), null);
                result.put("materialize_s", seconds(phase));
                result.put("total_s", seconds(started));
                describe(tm, result);
                materialization = tm.materialization();
            } else {
                LineageRecorder recorder = new LineageRecorder(LineageScope.all());
                TransitiveMaterializer tm = materializer(input.rules(), input.abox().asserted(), recorder);
                result.put("materialize_s", seconds(phase));
                phase = System.nanoTime();
                recorder.freeze();
                result.put("freeze_s", seconds(phase));
                if (combination == null) {
                    result.put("total_s", seconds(started));
                }
                describe(tm, result);
                result.put("recorded_firings", recorder.log().firingCount());
                result.put("observed_firings", recorder.observedFirings());
                result.put("recorded_triples", recorder.dictionary().size());
                materialization = tm.materialization();
                if (combination != null) {
                    result.put("bottom_derived", materialization.contains(bottom, bottom, bottom));
                    graph = derivations(input, tm, recorder, settings, result);
                    if (graph != null) {
                        // the derivations hold all that the propagation reads; the network and the log may go
                        materialization = null;
                        tm = null;
                        recorder = null;
                        phase = System.nanoTime();
                        Propagation propagation = propagate(graph, combination, settings.eps(), settings.maxUpdates());
                        result.put("propagate_s", seconds(phase));
                        result.put("total_s", seconds(started));
                        result.put("evaluations", propagation.evaluations());
                        result.put("updates", propagation.updates());
                        result.put("converged", propagation.converged());
                        result.put("last_change", propagation.lastChange());
                        if (!propagation.converged()) {
                            result.put("status", "update_cap_reached");
                        }
                        scores = new Scores(graph, propagation);
                    } else {
                        result.put("total_s", seconds(started));
                    }
                }
            }
            phase = System.nanoTime();
            if (graph != null) {
                result.put("materialized", graph.size());
            } else {
                result.put("materialized", facts(materialization, bottom).size());
                result.put("bottom_derived", materialization.contains(bottom, bottom, bottom));
            }
            result.put("count_s", seconds(phase));
            if (scores != null) {
                summarize(scores, result);
                if (settings.values()) {
                    phase = System.nanoTime();
                    result.put("values_written", writeValues(scores, output.resolve("values.jsonl")));
                    result.put("values", "values.jsonl");
                    result.put("write_s", seconds(phase));
                }
            }
            if ("running".equals(result.get("status"))) {
                result.put("status", "complete");
            }
        } catch (Throwable ex) {
            failure = ex;
            result.put("status", "failed");
            result.put("error", ex.toString());
        } finally {
            result.putIfAbsent("total_s", seconds(started));
            result.put("heap_peak_after_gc_mb", HeapPeak.peakAfterGcBytes() / 1048576.0);
            result.put("jvm", jvm());
            result.put("system_properties", properties());
            try {
                result.put("input", identity(inputDir, input == null ? null : input.file()));
                Map<String, Object> plans = new LinkedHashMap<>();
                plans.put("dir", plansDir.toAbsolutePath().toString());
                plans.put("files_sha256", filesSha256(plansDir));
                result.put("plans", plans);
            } catch (Exception ex) {
                result.put("identity_error", ex.toString());
            }
            Files.writeString(output.resolve("result.json"), json(result) + "\n", StandardOpenOption.CREATE_NEW);
        }
        if (failure instanceof Exception e) {
            throw e;
        }
        if (failure instanceof Error e) {
            throw e;
        }
        return result;
    }

    /**
     * The certain facts and the derivations of a recorded run, with their phases timed into the result; null, with the
     * status virtual_cap_exceeded, when the virtual derivations exceed their limit.
     */
    private static Hypergraph derivations(Input input, TransitiveMaterializer tm, LineageRecorder recorder,
                                          Settings settings, Map<String, Object> result) {
        long phase = System.nanoTime();
        Set<Triple> certain = settings.certainShortcut() ? certainFacts(input.rules(), input.abox(), input.bottom())
                : null;
        result.put("certain_s", seconds(phase));
        result.put("certain_facts", certain == null ? null : certain.size());
        phase = System.nanoTime();
        try {
            Hypergraph graph = build(tm.materialization(), recorder, input.abox(), certain, tm.split(), input.bottom(),
                    settings.maxVirtual());
            result.put("derivations_s", seconds(phase));
            result.putAll(graph.counts());
            return graph;
        } catch (VirtualCapExceeded ex) {
            result.put("derivations_s", seconds(phase));
            result.put("status", "virtual_cap_exceeded");
            result.put("virtual_derivations", ex.generated);
            result.put("virtual_cap_property", ex.property);
            return null;
        }
    }

    private static void describe(TransitiveMaterializer tm, Map<String, Object> result) {
        result.put("materializer", "org.probmat.closure.TransitiveMaterializer");
        result.put("inf_graph_class", tm.graph().getClass().getName());
        result.put("rules_fired", tm.graph().getNRulesFired());
        result.put("closure_rounds", tm.rounds());
        result.put("transitive_properties", tm.split().transitive().stream().map(CombinationRun::name).toList());
        result.put("symmetric_transitive_properties", symmetric(tm.split()).stream().map(CombinationRun::name).toList());
        result.put("materializer_profile", new LinkedHashMap<>(tm.profile()));
    }

    private static void summarize(Scores scores, Map<String, Object> result) {
        long atOne = 0;
        long uncertainAtOne = 0;
        for (int i = 0; i < scores.graph().size(); i++) {
            if (scores.propagation().values()[i] == 1.0) {
                atOne++;
                if (!scores.graph().certain(i)) {
                    uncertainAtOne++;
                }
            }
        }
        result.put("facts_scored", scores.graph().size());
        result.put("facts_at_one", atOne);
        result.put("propagated_facts_at_one", uncertainAtOne);
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Input

    /** Reads the plan bundle, the ABox of the annotation form and the rules, and checks that they belong together. */
    public static Input load(Path inputDir, Path plansDir, String annotation) throws IOException {
        PlanSet plans = PlanSet.read(plansDir);
        if (!plans.verifiedBundle()) {
            throw new IllegalArgumentException("A verified plan bundle is required");
        }
        if (plans.fullLineage()) {
            throw new IllegalArgumentException("Full-lineage bundles are not supported: the engine adds background "
                    + "triples to their input before it materializes");
        }
        Path file = inputDir.resolve(annotation.equals("A") ? "abox.ttl" : "events.jsonl");
        AnnotatedGraph abox = annotation.equals("A") ? AnnotatedGraph.read(file.toUri().toString()) : events(file);
        if (abox.asserted().contains(Node.ANY, SAME_AS, Node.ANY) || abox.asserted().contains(Node.ANY, DIFFERENT_FROM, Node.ANY)
                || abox.asserted().contains(Node.ANY, RDF.type.asNode(), NOTHING)) {
            throw new IllegalArgumentException("The ABox asserts owl:sameAs, owl:differentFrom or owl:Nothing; the engine "
                    + "would switch to the equality rules of the bundle, which this entry does not support");
        }
        List<Rule> rules = Rule.parseRules(Files.readString(plansDir.resolve("rules.jena")));
        plans.requireMatchingRules(rules);
        return new Input(plans, abox, rules, ProbMatEngine.bottomNode(plans), file);
    }

    /** An ABox from events.jsonl: every line {"terms": [s, p, o], "probability": p}, terms in N-Triples. */
    public static AnnotatedGraph events(Path events) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        try (var reader = Files.newBufferedReader(events, StandardCharsets.UTF_8)) {
            String line;
            while ((line = reader.readLine()) != null) {
                if (line.isBlank()) {
                    continue;
                }
                JsonObject row = JSON.parseAny(line).getAsObject();
                JsonArray terms = row.get("terms").getAsArray();
                if (terms.size() != 3) {
                    throw new IllegalArgumentException("An event needs three RDF terms: " + line);
                }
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

    // ---------------------------------------------------------------------------------------------------------------
    // Materialization

    /** Jena's forward RETE engine with every rule, bound as {@link GenericRuleReasoner} binds a graph, and prepared. */
    public static BasicForwardRuleInfGraph stock(List<Rule> rules, Graph data) {
        GenericRuleReasoner reasoner = new GenericRuleReasoner(rules);
        reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
        BasicForwardRuleInfGraph inf = (BasicForwardRuleInfGraph) reasoner.bind(data);
        inf.prepare();
        return inf;
    }

    /** The materializer of the engine after its run, with a listener of the rule firings or none. */
    public static TransitiveMaterializer materializer(List<Rule> rules, Graph data, FiringListener listener) {
        TransitiveMaterializer tm = new TransitiveMaterializer(rules, data, listener);
        tm.run();
        return tm;
    }

    /** The distinct triples of a materialization without those whose predicate is bottom. */
    public static Set<Triple> facts(Graph materialization, Node bottom) {
        Set<Triple> out = new HashSet<>();
        ExtendedIterator<Triple> it = materialization.find();
        try {
            while (it.hasNext()) {
                Triple t = it.next();
                if (!t.getPredicate().equals(bottom)) {
                    out.add(t);
                }
            }
        } finally {
            it.close();
        }
        return out;
    }

    /**
     * The facts that the asserted triples with probability 1 derive on their own: their materialization under the same
     * rules, without bottom. Each of them scores 1 under both combination rules.
     */
    public static Set<Triple> certainFacts(List<Rule> rules, AnnotatedGraph abox, Node bottom) {
        Graph certain = GraphMemFactory.createDefaultGraph();
        abox.probabilities().forEach((t, p) -> {
            if (p == 1.0) {
                certain.add(t);
            }
        });
        return facts(materializer(rules, certain, null).materialization(), bottom);
    }

    /** The IRI of a property, or its Jena text if it has none. */
    static String name(Node n) {
        return n.isURI() ? n.getURI() : n.toString();
    }

    /** The transitive properties of a split whose symmetry rule is among the remaining rules. */
    static Set<Node> symmetric(TransitiveMaterializer.Split split) {
        Set<Node> transitive = new HashSet<>(split.transitive());
        Set<Node> out = new LinkedHashSet<>();
        for (Rule r : split.others()) {
            Node p = TransitiveMaterializer.symmetryOf(r);
            if (p != null && transitive.contains(p)) {
                out.add(p);
            }
        }
        return out;
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Derivations

    /** The virtual derivations exceeded their limit while the derivations of a property were built. */
    public static final class VirtualCapExceeded extends RuntimeException {
        private static final long serialVersionUID = 1L;
        public final long generated;
        public final String property;

        VirtualCapExceeded(long generated, long cap, Node property) {
            super("more than " + cap + " virtual derivations, at " + property, null, false, false);
            this.generated = generated;
            this.property = name(property);
        }
    }

    /** A growable array of ints. */
    static final class Ints {
        private int[] data;
        private int size;

        Ints(int capacity) {
            data = new int[Math.max(4, capacity)];
        }

        void add(int value) {
            if (size == data.length) {
                if (size >= Integer.MAX_VALUE - 8) {
                    throw new IllegalStateException("more than " + size + " ints in one array");
                }
                data = Arrays.copyOf(data, (int) Math.min((long) size + (size >> 1) + 1, Integer.MAX_VALUE - 8));
            }
            data[size++] = value;
        }

        int get(int i) {
            return data[i];
        }

        void set(int i, int value) {
            data[i] = value;
        }

        int size() {
            return size;
        }

        void clear() {
            size = 0;
        }

        int[] array() {
            return data;
        }

        int[] toArray() {
            return Arrays.copyOf(data, size);
        }
    }

    /**
     * The facts of a materialization with their base values and the deduplicated derivations of the facts that are
     * not certain, as compact arrays: the derivations of fact i are derivationStart[i] to derivationStart[i + 1], and
     * the stored body of derivation d is body[bodyStart[d]] to body[bodyStart[d + 1]], without its certain members.
     */
    public static final class Hypergraph {
        final List<Triple> facts;
        final Map<Triple, Integer> index;
        final double[] base;
        final boolean[] certain;
        final int[] derivationStart;
        final int[] bodyStart;
        final int[] body;
        final Map<String, Object> counts;

        Hypergraph(List<Triple> facts, Map<Triple, Integer> index, double[] base, boolean[] certain, int[] derivationStart,
                   int[] bodyStart, int[] body, Map<String, Object> counts) {
            this.facts = facts;
            this.index = index;
            this.base = base;
            this.certain = certain;
            this.derivationStart = derivationStart;
            this.bodyStart = bodyStart;
            this.body = body;
            this.counts = counts;
        }

        public int size() {
            return facts.size();
        }

        public Triple fact(int i) {
            return facts.get(i);
        }

        /** The index of a fact, or -1. */
        public int indexOf(Triple t) {
            Integer i = index.get(t);
            return i == null ? -1 : i;
        }

        public boolean certain(int i) {
            return certain[i];
        }

        public double base(int i) {
            return base[i];
        }

        /** The number of stored derivations of a fact; 0 for a certain fact. */
        public int derivations(int i) {
            return derivationStart[i + 1] - derivationStart[i];
        }

        /** The counts of the construction, under the names of result.json. */
        public Map<String, Object> counts() {
            return counts;
        }
    }

    /**
     * The derivations of the materialization of a recorded run.
     *
     * @param materialization the materialization of the recorded run
     * @param recorder its recorder over {@link LineageScope#all()}, frozen
     * @param certainFacts the facts that score 1 without propagation ({@link #certainFacts}), or null to propagate every
     *     fact
     * @param split the transitive properties of the run, whose pairs get virtual derivations
     * @param maxVirtual the largest number of virtual derivations generated before deduplication
     * @throws VirtualCapExceeded beyond maxVirtual
     */
    public static Hypergraph build(Graph materialization, LineageRecorder recorder, AnnotatedGraph abox,
                                   Set<Triple> certainFacts, TransitiveMaterializer.Split split, Node bottom,
                                   long maxVirtual) {
        List<Triple> facts = new ArrayList<>();
        Map<Triple, Integer> index = new HashMap<>();
        ExtendedIterator<Triple> it = materialization.find();
        try {
            while (it.hasNext()) {
                Triple t = it.next();
                if (!t.getPredicate().equals(bottom) && index.putIfAbsent(t, facts.size()) == null) {
                    facts.add(t);
                }
            }
        } finally {
            it.close();
        }
        int n = facts.size();
        double[] base = new double[n];
        boolean[] certain = new boolean[n];
        for (int i = 0; i < n; i++) {
            Triple t = facts.get(i);
            if (abox.isAsserted(t)) {
                base[i] = abox.probability(t);
            }
        }
        if (certainFacts != null) {
            for (Triple t : certainFacts) {
                Integer i = index.get(t);
                if (i == null) {
                    throw new IllegalStateException("a fact of the certain triples is not materialized: " + t);
                }
                certain[i] = true;
            }
        }
        TripleDictionary dictionary = recorder.dictionary();
        DerivationLog log = recorder.log();
        int[] dictionaryToFact = new int[dictionary.size()];
        int[] factToDictionary = new int[n];
        Arrays.fill(factToDictionary, -1);
        long firingsWithoutFactHead = 0;
        long firingsOfCertainHeads = 0;
        for (int id = 0; id < dictionary.size(); id++) {
            Integer f = index.get(dictionary.triple(id));
            dictionaryToFact[id] = f == null ? -1 : f;
            if (f == null) {
                firingsWithoutFactHead += log.derivationCount(id);
            } else {
                factToDictionary[f] = id;
                if (certain[f]) {
                    firingsOfCertainHeads += log.derivationCount(id);
                }
            }
        }
        // The transitive properties, their uncertain facts and the out-lists of the subjects of those facts.
        Set<Node> transitive = new HashSet<>(split.transitive());
        Set<Node> symmetric = symmetric(split);
        long certainPairs = 0;
        Map<Node, Map<Node, Ints>> out = new HashMap<>();
        for (int i = 0; i < n; i++) {
            Triple t = facts.get(i);
            if (transitive.contains(t.getPredicate())) {
                if (certain[i]) {
                    certainPairs++;
                } else {
                    out.computeIfAbsent(t.getPredicate(), k -> new HashMap<>()).putIfAbsent(t.getSubject(), new Ints(4));
                }
            }
        }
        if (!out.isEmpty()) {
            for (int i = 0; i < n; i++) {
                Triple t = facts.get(i);
                Map<Node, Ints> bySubject = out.get(t.getPredicate());
                Ints list = bySubject == null ? null : bySubject.get(t.getSubject());
                if (list != null) {
                    list.add(i);
                }
            }
        }
        Builder b = new Builder(n, certain);
        long virtualGenerated = 0;
        for (int i = 0; i < n; i++) {
            b.startHead(i);
            if (certain[i]) {
                b.endHead();
                continue;
            }
            int h = factToDictionary[i];
            if (h >= 0) {
                for (int k = 0; k < log.derivationCount(h); k++) {
                    int pos = log.derivation(h, k);
                    int length = log.bodyLengthAt(pos);
                    b.startCandidate();
                    boolean known = true;
                    for (int j = 0; j < length && known; j++) {
                        int f = dictionaryToFact[log.bodyAt(pos, j)];
                        if (f < 0) {
                            known = false;
                        } else {
                            b.member(f);
                        }
                    }
                    if (known) {
                        b.endCandidate(true);
                    } else {
                        b.dropCandidate();
                    }
                }
            }
            Triple t = facts.get(i);
            Node p = t.getPredicate();
            if (transitive.contains(p)) {
                Ints ys = out.get(p).get(t.getSubject());
                for (int k = 0; k < ys.size(); k++) {
                    int xy = ys.get(k);
                    Integer yz = index.get(Triple.create(facts.get(xy).getObject(), p, t.getObject()));
                    if (yz != null) {
                        if (++virtualGenerated > maxVirtual) {
                            throw new VirtualCapExceeded(virtualGenerated, maxVirtual, p);
                        }
                        b.startCandidate();
                        b.member(xy);
                        b.member(yz);
                        b.endCandidate(false);
                    }
                }
                if (symmetric.contains(p)) {
                    Integer zx = index.get(Triple.create(t.getObject(), p, t.getSubject()));
                    if (zx != null) {
                        if (++virtualGenerated > maxVirtual) {
                            throw new VirtualCapExceeded(virtualGenerated, maxVirtual, p);
                        }
                        b.startCandidate();
                        b.member(zx);
                        b.endCandidate(false);
                    }
                }
            }
            b.endHead();
        }
        Map<String, Object> counts = new LinkedHashMap<>();
        counts.put("facts", n);
        counts.put("certain_flagged", certainFacts == null ? null : certainFacts.size());
        counts.put("firings_without_fact_head", firingsWithoutFactHead);
        counts.put("firings_of_certain_heads", firingsOfCertainHeads);
        counts.put("virtual_derivations", virtualGenerated);
        counts.put("certain_closure_pairs_not_expanded", certainPairs);
        counts.put("derivations_dropped_unknown_body", b.droppedUnknown);
        counts.put("derivations_dropped_head_in_body", b.droppedHeadInBody);
        counts.put("derivations_duplicate", b.duplicates);
        counts.put("derivations_recorded_kept", b.recordedKept);
        counts.put("derivations_virtual_kept", b.virtualKept);
        counts.put("derivations_distinct", b.recordedKept + b.virtualKept);
        counts.put("body_members_stored", (long) b.body.size());
        counts.put("body_members_certain_dropped", b.certainMembersDropped);
        return new Hypergraph(facts, index, base, certain, b.derivationStart, b.bodyStart.toArray(), b.body.toArray(),
                counts);
    }

    /**
     * Collects the candidate derivations of one head, deduplicates them as sets of body facts, and appends the kept
     * ones without their certain members.
     */
    private static final class Builder {
        final boolean[] certain;
        final int[] derivationStart;
        final Ints bodyStart = new Ints(1 << 10);
        final Ints body = new Ints(1 << 10);
        /** The candidates of the current head: their full bodies, sorted and distinct, one after the other. */
        final Ints pool = new Ints(64);
        final Ints candidateStart = new Ints(16);
        final Ints candidateRecorded = new Ints(16);
        final Set<Slice> seen = new HashSet<>();
        int head;
        int open;
        boolean headInBody;
        long droppedUnknown;
        long droppedHeadInBody;
        long duplicates;
        long recordedKept;
        long virtualKept;
        long certainMembersDropped;

        Builder(int n, boolean[] certain) {
            this.certain = certain;
            this.derivationStart = new int[n + 1];
            bodyStart.add(0);
        }

        void startHead(int i) {
            head = i;
            derivationStart[i] = bodyStart.size() - 1;
            pool.clear();
            candidateStart.clear();
            candidateRecorded.clear();
        }

        void startCandidate() {
            open = pool.size();
            headInBody = false;
        }

        void member(int f) {
            if (f == head) {
                headInBody = true;
            }
            pool.add(f);
        }

        void dropCandidate() {
            pool.size = open;
            droppedUnknown++;
        }

        /** Sorts the members of the open candidate and removes repeated ones; keeps it unless it contains the head. */
        void endCandidate(boolean recorded) {
            if (headInBody) {
                pool.size = open;
                droppedHeadInBody++;
                return;
            }
            int[] a = pool.array();
            int end = pool.size();
            for (int x = open + 1; x < end; x++) {
                int v = a[x];
                int y = x - 1;
                while (y >= open && a[y] > v) {
                    a[y + 1] = a[y];
                    y--;
                }
                a[y + 1] = v;
            }
            int w = open;
            for (int x = open; x < end; x++) {
                if (x == open || a[x] != a[w - 1]) {
                    a[w++] = a[x];
                }
            }
            pool.size = w;
            candidateStart.add(open);
            candidateRecorded.add(recorded ? 1 : 0);
        }

        void endHead() {
            int k = candidateStart.size();
            int[] a = pool.array();
            boolean useSet = k > 8;
            if (useSet) {
                seen.clear();
            }
            for (int c = 0; c < k; c++) {
                int from = candidateStart.get(c);
                int to = c + 1 < k ? candidateStart.get(c + 1) : pool.size();
                boolean duplicate = false;
                if (useSet) {
                    duplicate = !seen.add(new Slice(a, from, to));
                } else {
                    for (int e = 0; e < c && !duplicate; e++) {
                        int f2 = candidateStart.get(e);
                        int t2 = e + 1 < k ? candidateStart.get(e + 1) : pool.size();
                        duplicate = Arrays.equals(a, from, to, a, f2, t2);
                    }
                }
                if (duplicate) {
                    duplicates++;
                    continue;
                }
                for (int x = from; x < to; x++) {
                    if (certain[a[x]]) {
                        certainMembersDropped++;
                    } else {
                        body.add(a[x]);
                    }
                }
                bodyStart.add(body.size());
                if (candidateRecorded.get(c) == 1) {
                    recordedKept++;
                } else {
                    virtualKept++;
                }
            }
            if (useSet) {
                seen.clear();
            }
            derivationStart[head + 1] = bodyStart.size() - 1;
        }
    }

    /** A body as a range of an int array that is not written again while the slice is in use. */
    private static final class Slice {
        final int[] data;
        final int from;
        final int to;
        final int hash;

        Slice(int[] data, int from, int to) {
            this.data = data;
            this.from = from;
            this.to = to;
            int h = 1;
            for (int i = from; i < to; i++) {
                h = 31 * h + data[i];
            }
            this.hash = h;
        }

        @Override
        public int hashCode() {
            return hash;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof Slice s && hash == s.hash && Arrays.equals(data, from, to, s.data, s.from, s.to);
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Propagation

    /** The values of a propagation, by fact index, and how it ended. */
    public record Propagation(double[] values, long evaluations, long updates, boolean converged, double lastChange) {}

    /** The scores of a run: the facts with their derivations, and the propagation over them. */
    public record Scores(Hypergraph graph, Propagation propagation) {
        /** The score of a fact; NaN if it is not a fact of the materialization. */
        public double score(Triple t) {
            int i = graph.indexOf(t);
            return i < 0 ? Double.NaN : propagation.values()[i];
        }

        /** Every fact with its score. */
        public Map<Triple, Double> asMap() {
            Map<Triple, Double> out = new HashMap<>();
            for (int i = 0; i < graph.size(); i++) {
                out.put(graph.fact(i), propagation.values()[i]);
            }
            return out;
        }
    }

    /**
     * The least fixpoint of a combination rule over the derivations, by a work list from 0; see the class comment.
     *
     * @param eps a fact whose value changes by less than eps does not put its readers back on the list
     * @param maxUpdates the largest number of evaluations
     */
    public static Propagation propagate(Hypergraph g, Combination rule, double eps, long maxUpdates) {
        int n = g.size();
        int[] ds = g.derivationStart;
        int[] bs = g.bodyStart;
        int[] body = g.body;
        boolean[] certain = g.certain;
        // The readers of every fact: the heads whose stored derivations contain it, each once.
        int[] readerStart = new int[n + 1];
        int[] mark = new int[n];
        Arrays.fill(mark, -1);
        for (int h = 0; h < n; h++) {
            for (int p = bs[ds[h]]; p < bs[ds[h + 1]]; p++) {
                int f = body[p];
                if (mark[f] != h) {
                    mark[f] = h;
                    readerStart[f + 1]++;
                }
            }
        }
        for (int f = 0; f < n; f++) {
            readerStart[f + 1] += readerStart[f];
        }
        int[] readers = new int[readerStart[n]];
        int[] fill = Arrays.copyOf(readerStart, n);
        Arrays.fill(mark, -1);
        for (int h = 0; h < n; h++) {
            for (int p = bs[ds[h]]; p < bs[ds[h + 1]]; p++) {
                int f = body[p];
                if (mark[f] != h) {
                    mark[f] = h;
                    readers[fill[f]++] = h;
                }
            }
        }
        mark = null;
        fill = null;
        int[] order = order(g);
        double[] v = new double[n];
        for (int i = 0; i < n; i++) {
            if (certain[i]) {
                v[i] = 1.0;
            }
        }
        int capacity = order.length + 1;
        int[] queue = new int[capacity];
        boolean[] queued = new boolean[n];
        int first = 0;
        int size = 0;
        for (int i : order) {
            queue[size++] = i;
            queued[i] = true;
        }
        long evaluations = 0;
        long updates = 0;
        double lastChange = 0.0;
        boolean max = rule == Combination.MAX;
        while (size > 0 && evaluations < maxUpdates) {
            int i = queue[first];
            first = first + 1 == capacity ? 0 : first + 1;
            size--;
            queued[i] = false;
            evaluations++;
            double old = v[i];
            if (old >= 1.0) {
                continue;
            }
            double nv = g.base[i];
            for (int d = ds[i]; d < ds[i + 1] && nv < 1.0; d++) {
                double product = 1.0;
                for (int p = bs[d]; p < bs[d + 1]; p++) {
                    product *= v[body[p]];
                }
                if (max) {
                    if (product > nv) {
                        nv = product;
                    }
                } else {
                    nv = nv + (1.0 - nv) * product;
                }
            }
            if (nv > old) {
                v[i] = nv;
                updates++;
                double change = nv - old;
                lastChange = change;
                if (change >= eps) {
                    for (int r = readerStart[i]; r < readerStart[i + 1]; r++) {
                        int h = readers[r];
                        if (!queued[h] && v[h] < 1.0) {
                            int last = first + size;
                            queue[last >= capacity ? last - capacity : last] = h;
                            size++;
                            queued[h] = true;
                        }
                    }
                }
            }
        }
        return new Propagation(v, evaluations, updates, size == 0, lastChange);
    }

    /**
     * The facts that are not certain, in the order of the strongly connected components of the graph from a head to
     * the stored members of its derivations, components of body facts first (Tarjan's algorithm without recursion).
     */
    static int[] order(Hypergraph g) {
        int n = g.size();
        int[] ds = g.derivationStart;
        int[] bs = g.bodyStart;
        int[] body = g.body;
        int[] index = new int[n];
        Arrays.fill(index, -1);
        int[] low = new int[n];
        boolean[] onStack = new boolean[n];
        int[] stack = new int[n];
        int[] callNode = new int[n];
        int[] callEdge = new int[n];
        int uncertain = 0;
        for (int i = 0; i < n; i++) {
            if (!g.certain[i]) {
                uncertain++;
            }
        }
        int[] order = new int[uncertain];
        int emitted = 0;
        int counter = 0;
        int sp = 0;
        for (int s = 0; s < n; s++) {
            if (g.certain[s] || index[s] >= 0) {
                continue;
            }
            int csp = 0;
            index[s] = low[s] = counter++;
            stack[sp++] = s;
            onStack[s] = true;
            callNode[csp] = s;
            callEdge[csp] = bs[ds[s]];
            csp++;
            while (csp > 0) {
                int u = callNode[csp - 1];
                int e = callEdge[csp - 1];
                if (e < bs[ds[u + 1]]) {
                    callEdge[csp - 1] = e + 1;
                    int w = body[e];
                    if (g.certain[w]) {
                        continue;
                    }
                    if (index[w] < 0) {
                        index[w] = low[w] = counter++;
                        stack[sp++] = w;
                        onStack[w] = true;
                        callNode[csp] = w;
                        callEdge[csp] = bs[ds[w]];
                        csp++;
                    } else if (onStack[w] && index[w] < low[u]) {
                        low[u] = index[w];
                    }
                } else {
                    csp--;
                    if (csp > 0) {
                        int parent = callNode[csp - 1];
                        if (low[u] < low[parent]) {
                            low[parent] = low[u];
                        }
                    }
                    if (low[u] == index[u]) {
                        int w;
                        do {
                            w = stack[--sp];
                            onStack[w] = false;
                            order[emitted++] = w;
                        } while (w != u);
                    }
                }
            }
        }
        return order;
    }

    /**
     * The scores of every fact for a combination rule, without timing: materialization with a recorder of every
     * firing, the certain facts if the settings ask for them, the derivations and the propagation.
     */
    public static Scores scores(List<Rule> rules, AnnotatedGraph abox, Node bottom, Combination rule, Settings settings) {
        LineageRecorder recorder = new LineageRecorder(LineageScope.all());
        TransitiveMaterializer tm = materializer(rules, abox.asserted(), recorder);
        recorder.freeze();
        Set<Triple> certain = settings.certainShortcut() ? certainFacts(rules, abox, bottom) : null;
        Hypergraph graph = build(tm.materialization(), recorder, abox, certain, tm.split(), bottom, settings.maxVirtual());
        return new Scores(graph, propagate(graph, rule, settings.eps(), settings.maxUpdates()));
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Output

    /** Writes the scores, one fact per line in the order of the N-Triples text; returns the number of lines. */
    static long writeValues(Scores scores, Path file) throws IOException {
        Hypergraph g = scores.graph();
        String[] text = new String[g.size()];
        Integer[] order = new Integer[g.size()];
        for (int i = 0; i < g.size(); i++) {
            text[i] = nt(g.fact(i));
            order[i] = i;
        }
        Arrays.sort(order, (a, b) -> text[a].compareTo(text[b]));
        try (BufferedWriter w = Files.newBufferedWriter(file, StandardCharsets.UTF_8, StandardOpenOption.CREATE_NEW)) {
            for (int i : order) {
                w.write("{\"fact\": ");
                w.write(quote(text[i]));
                w.write(", \"score\": ");
                w.write(Double.toString(scores.propagation().values()[i]));
                w.write("}\n");
            }
        }
        return g.size();
    }

    /** The N-Triples statement of a triple. */
    public static String nt(Triple t) {
        return NodeFmtLib.strNT(t.getSubject()) + " " + NodeFmtLib.strNT(t.getPredicate()) + " "
                + NodeFmtLib.strNT(t.getObject()) + " .";
    }

    private static Map<String, Object> identity(Path inputDir, Path file) throws IOException {
        Map<String, Object> out = new LinkedHashMap<>();
        out.put("dir", inputDir.toAbsolutePath().toString());
        Path inputJson = inputDir.resolve("input.json");
        out.put("input_json_sha256", Files.isRegularFile(inputJson) ? sha256(inputJson) : null);
        out.put("file", file == null ? null : file.getFileName().toString());
        out.put("file_sha256", file != null && Files.isRegularFile(file) ? sha256(file) : null);
        return out;
    }

    /** The sha256 of every regular file below a directory, by path relative to it. */
    static Map<String, Object> filesSha256(Path dir) throws IOException {
        Map<String, Object> out = new TreeMap<>();
        try (Stream<Path> files = Files.walk(dir)) {
            for (Path p : files.filter(Files::isRegularFile).sorted().toList()) {
                out.put(dir.relativize(p).toString().replace('\\', '/'), sha256(p));
            }
        }
        return out;
    }

    static String sha256(Path file) throws IOException {
        MessageDigest md;
        try {
            md = MessageDigest.getInstance("SHA-256");
        } catch (NoSuchAlgorithmException e) {
            throw new IllegalStateException(e);
        }
        byte[] buffer = new byte[1 << 16];
        try (InputStream in = Files.newInputStream(file)) {
            int k;
            while ((k = in.read(buffer)) > 0) {
                md.update(buffer, 0, k);
            }
        }
        return HexFormat.of().formatHex(md.digest());
    }

    private static Map<String, Object> jvm() {
        Map<String, Object> out = new LinkedHashMap<>();
        List<String> arguments = ManagementFactory.getRuntimeMXBean().getInputArguments();
        String xmx = null;
        for (String a : arguments) {
            if (a.startsWith("-Xmx")) {
                xmx = a.substring(4);
            }
        }
        out.put("xmx", xmx);
        out.put("heap_max_mb", Runtime.getRuntime().maxMemory() / 1048576.0);
        out.put("available_processors", Runtime.getRuntime().availableProcessors());
        out.put("input_arguments", arguments);
        for (String key : List.of("java.version", "java.vendor", "java.vm.name", "java.vm.version", "os.name", "os.arch",
                "os.version")) {
            out.put(key, System.getProperty(key));
        }
        return out;
    }

    private static Map<String, Object> properties() {
        Map<String, Object> out = new TreeMap<>();
        for (String key : System.getProperties().stringPropertyNames()) {
            if (key.startsWith("probmat.") || key.startsWith("combination.")) {
                out.put(key, System.getProperty(key));
            }
        }
        return out;
    }

    private static double seconds(long start) {
        return (System.nanoTime() - start) / 1e9;
    }

    /** JSON of maps, iterables, strings, numbers (non-finite ones as null), booleans and nulls. */
    static String json(Object value) {
        StringBuilder sb = new StringBuilder();
        json(value, sb, "");
        return sb.toString();
    }

    private static void json(Object value, StringBuilder sb, String indent) {
        if (value == null || value instanceof Double d && !Double.isFinite(d) || value instanceof Float f && !Float.isFinite(f)) {
            sb.append("null");
        } else if (value instanceof Number || value instanceof Boolean) {
            sb.append(value);
        } else if (value instanceof Map<?, ?> map) {
            if (map.isEmpty()) {
                sb.append("{}");
                return;
            }
            String inner = indent + "  ";
            sb.append("{\n");
            int k = 0;
            for (Map.Entry<?, ?> e : map.entrySet()) {
                sb.append(inner).append(quote(String.valueOf(e.getKey()))).append(": ");
                json(e.getValue(), sb, inner);
                sb.append(++k < map.size() ? ",\n" : "\n");
            }
            sb.append(indent).append('}');
        } else if (value instanceof Collection<?> items) {
            sb.append('[');
            int k = 0;
            for (Object item : items) {
                if (k++ > 0) {
                    sb.append(", ");
                }
                json(item, sb, indent);
            }
            sb.append(']');
        } else {
            sb.append(quote(String.valueOf(value)));
        }
    }

    static String quote(String s) {
        StringBuilder sb = new StringBuilder(s.length() + 2).append('"');
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"' -> sb.append("\\\"");
                case '\\' -> sb.append("\\\\");
                case '\n' -> sb.append("\\n");
                case '\r' -> sb.append("\\r");
                case '\t' -> sb.append("\\t");
                default -> {
                    if (c < 0x20) {
                        sb.append(String.format("\\u%04x", (int) c));
                    } else {
                        sb.append(c);
                    }
                }
            }
        }
        return sb.append('"').toString();
    }
}
