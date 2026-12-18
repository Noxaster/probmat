package org.probmat.io;

import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.DigestInputStream;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.Comparator;
import java.util.HexFormat;
import java.util.LinkedHashSet;
import java.util.Set;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.datatypes.TypeMapper;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.engine.ProbMatEngine;
import org.probmat.plan.PlanSet;

/** Portable provenance: primitive events, shared rule firings, and the plans needed to recover omitted proofs. */
public final class ProvenanceBundle {
    private static final String FORMAT = "probmat-provenance";
    private static final String REPLAY_FORMAT = "probmat-query-replay";
    private static final int VERSION = 1;

    private ProvenanceBundle() {}

    public record Loaded(ProbMatEngine engine, Graph metadata) {
        public org.probmat.prob.Dnf lineage(Triple fact) {
            return engine.lineageDnf(fact);
        }
    }

    /** Writes a new directory. No per-fact marginal is made into a new independent event. */
    public static void writeReplay(Path plans, AnnotatedGraph input, Path destination) throws IOException {
        write(plans, input, null, destination);
    }

    /** Saves a materialization and its recorded proofs without expanding per-fact DNF formulas.
     * The supplied engine must have been built from the same input and plan bundle.
     */
    public static void write(Path plans, AnnotatedGraph input, ProbMatEngine engine, Path destination) throws IOException {
        if (PlanBundle.verify(plans) == null) throw new IllegalArgumentException("A verified generated plan bundle is required");
        Path target = destination.toAbsolutePath().normalize();
        if (Files.exists(target)) throw new IllegalArgumentException("Snapshot already exists: " + target);
        Files.createDirectories(target.getParent());
        Path staging = Files.createDirectory(target);
        boolean complete = false;
        try {
            JsonObject source = JSON.parseAny(Files.readString(plans.resolve("source.json"))).getAsObject();
            Set<String> names = new LinkedHashSet<>(source.get("files_sha256").getAsObject().keys());
            names.add("source.json");
            Path copiedPlans = Files.createDirectory(staging.resolve("plans"));
            JsonObject hashes = new JsonObject();
            for (String name : names) {
                filename(name);
                Files.copy(plans.resolve(name), copiedPlans.resolve(name));
                hashes.put(name, hash(copiedPlans.resolve(name)));
            }
            PlanSet.read(copiedPlans);
            writeGraph(staging.resolve("events.jsonl"), input.planGraph());
            Graph metadata = metadata(input);
            try { writeGraph(staging.resolve("metadata.jsonl"), metadata); }
            finally { metadata.close(); }
            JsonObject manifest = new JsonObject();
            manifest.put("format", engine == null ? REPLAY_FORMAT : FORMAT);
            manifest.put("version", VERSION);
            manifest.put("event_model", "independent-asserted-triples");
            manifest.put("events_sha256", hash(staging.resolve("events.jsonl")));
            manifest.put("metadata_sha256", hash(staging.resolve("metadata.jsonl")));
            manifest.put("plan_files_sha256", hashes);
            if (engine != null) {
                manifest.put("recovery", "rematerialize-original-events");
                manifest.put("recording", "selective-rule-firings");
                manifest.put("materialization", writeMaterialization(staging, engine));
            }
            Files.writeString(staging.resolve("snapshot.json"), JSON.toString(manifest));
            complete = true;
        } finally {
            if (!complete && Files.exists(staging)) {
                try (var paths = Files.walk(staging)) {
                    for (Path path : paths.sorted(Comparator.reverseOrder()).toList()) Files.delete(path);
                }
            }
        }
    }

    /** Verifies all inputs, rematerializes them, and leaves detailed lineage expansion on demand. */
    public static Loaded read(Path directory) throws IOException {
        JsonObject manifest = JSON.parseAny(Files.readString(directory.resolve("snapshot.json"))).getAsObject();
        String format = manifest.get("format").getAsString().value();
        if ((!format.equals(FORMAT) && !format.equals(REPLAY_FORMAT))
                || manifest.get("version").getAsNumber().value().intValue() != VERSION
                || !manifest.get("event_model").getAsString().value().equals("independent-asserted-triples")) {
            throw new IllegalArgumentException("Unsupported query snapshot format or version");
        }
        if (format.equals(FORMAT)) {
            if (!manifest.hasKey("recovery") || !manifest.hasKey("materialization")
                    || !manifest.get("recovery").getAsString().value().equals("rematerialize-original-events"))
                throw new IllegalArgumentException("Unsupported provenance recovery mode");
            var materialization = manifest.get("materialization").getAsObject();
            if (!materialization.hasKey("files_sha256")) throw new IllegalArgumentException("Missing provenance checksums");
            var files = materialization.get("files_sha256").getAsObject();
            for (String name : Set.of("materialized.jsonl", "dictionary.jsonl", "derivations.jsonl", "rules.jsonl")) {
                if (!files.hasKey(name)) throw new IllegalArgumentException("Provenance bundle omits " + name);
                verify(directory.resolve(name), files.get(name).getAsString().value());
            }
        }
        verify(directory.resolve("events.jsonl"), manifest.get("events_sha256").getAsString().value());
        verify(directory.resolve("metadata.jsonl"), manifest.get("metadata_sha256").getAsString().value());
        Path plans = directory.resolve("plans");
        JsonObject hashes = manifest.get("plan_files_sha256").getAsObject();
        for (String required : Set.of("source.json", "tbox.ttl", "rules.json", "rules.jena", "plans.json")) {
            if (!hashes.hasKey(required)) throw new IllegalArgumentException("Snapshot omits " + required);
        }
        for (String name : hashes.keys()) {
            filename(name);
            verify(plans.resolve(name), hashes.get(name).getAsString().value());
        }
        JsonObject source = JSON.parseAny(Files.readString(plans.resolve("source.json"))).getAsObject();
        for (String name : source.get("files_sha256").getAsObject().keys()) {
            if (!hashes.hasKey(name)) throw new IllegalArgumentException("Snapshot omits plan file: " + name);
        }
        PlanSet planSet = PlanSet.read(plans);
        if (!planSet.verifiedBundle()) throw new IllegalArgumentException("Snapshot requires a verified plan bundle");
        AnnotatedGraph input = AnnotatedGraph.of(readGraph(directory.resolve("events.jsonl")), AnnotatedGraph.PROB);
        Graph metadata = readGraph(directory.resolve("metadata.jsonl"));
        return new Loaded(new ProbMatEngine(planSet, input, Rule.parseRules(Files.readString(plans.resolve("rules.jena")))), metadata);
    }

    private static void filename(String name) {
        if (name.isEmpty() || name.equals(".") || name.equals("..") || name.contains("/") || name.contains("\\")
                || name.contains(":")) throw new IllegalArgumentException("Invalid snapshot filename: " + name);
    }

    private static Graph metadata(AnnotatedGraph input) {
        Graph result = GraphMemFactory.createDefaultGraph();
        var triples = input.source().find();
        try {
            while (triples.hasNext()) {
                Triple triple = triples.next();
                if (!input.isAsserted(triple)) result.add(triple);
            }
        } finally { triples.close(); }
        return result;
    }

    private static JsonObject writeMaterialization(Path directory, ProbMatEngine engine) throws IOException {
        writeGraph(directory.resolve("materialized.jsonl"), engine.graph());
        var recorder = engine.recorder();
        recorder.freeze();
        var dictionary = recorder.dictionary();
        var log = recorder.log();
        Set<Integer> writtenRules = new java.util.HashSet<>();
        try (var facts = Files.newBufferedWriter(directory.resolve("dictionary.jsonl"));
             var proofs = Files.newBufferedWriter(directory.resolve("derivations.jsonl"));
             var rules = Files.newBufferedWriter(directory.resolve("rules.jsonl"))) {
            for (int id = 0; id < dictionary.size(); id++) {
                JsonObject fact = new JsonObject();
                fact.put("id", id);
                fact.put("triple", triple(dictionary.triple(id)));
                line(facts, fact);
                for (int k = 0; k < log.derivationCount(id); k++) {
                    int position = log.derivation(id, k), ruleId = log.ruleAt(position);
                    if (writtenRules.add(ruleId)) {
                        JsonObject rule = new JsonObject();
                        rule.put("id", ruleId);
                        rule.put("rule", recorder.rule(ruleId).toString());
                        line(rules, rule);
                    }
                    JsonObject proof = new JsonObject();
                    proof.put("head", id);
                    proof.put("rule", ruleId);
                    JsonArray body = new JsonArray();
                    for (int j = 0; j < log.bodyLengthAt(position); j++) body.add(log.bodyAt(position, j));
                    proof.put("body", body);
                    line(proofs, proof);
                }
            }
        }
        JsonObject result = new JsonObject(), hashes = new JsonObject();
        result.put("facts", engine.graph().size());
        result.put("dictionary_facts", dictionary.size());
        result.put("recorded_firings", log.firingCount());
        for (String name : java.util.List.of("materialized.jsonl", "dictionary.jsonl", "derivations.jsonl", "rules.jsonl"))
            hashes.put(name, hash(directory.resolve(name)));
        result.put("files_sha256", hashes);
        return result;
    }

    private static void line(java.io.BufferedWriter writer, JsonValue value) throws IOException {
        writer.write(JSON.toStringFlat(value));
        writer.newLine();
    }

    private static void writeGraph(Path file, Graph graph) throws IOException {
        try (var out = Files.newBufferedWriter(file)) {
            var triples = graph.find();
            try {
                while (triples.hasNext()) {
                    out.write(JSON.toStringFlat(triple(triples.next())));
                    out.newLine();
                }
            } finally { triples.close(); }
        }
    }

    private static Graph readGraph(Path file) throws IOException {
        Graph graph = GraphMemFactory.createDefaultGraph();
        try (var lines = Files.newBufferedReader(file)) {
            for (String line; (line = lines.readLine()) != null;) graph.add(triple(JSON.parseAny(line).getAsArray()));
        }
        return graph;
    }

    private static JsonArray triple(Triple triple) {
        JsonArray result = new JsonArray();
        result.add(node(triple.getSubject()));
        result.add(node(triple.getPredicate()));
        result.add(node(triple.getObject()));
        return result;
    }

    private static Triple triple(JsonArray triple) {
        if (triple.size() != 3) throw new IllegalArgumentException("Expected three RDF terms");
        return Triple.create(node(triple.get(0)), node(triple.get(1)), node(triple.get(2)));
    }

    private static JsonObject node(Node node) {
        JsonObject result = new JsonObject();
        if (node.isURI()) result.put("iri", node.getURI());
        else if (node.isBlank()) result.put("blank", node.getBlankNodeLabel());
        else if (node.isTripleTerm()) result.put("triple", triple(node.getTriple()));
        else if (node.isLiteral()) {
            result.put("lex", node.getLiteralLexicalForm());
            result.put("datatype", node.getLiteralDatatypeURI());
            result.put("lang", node.getLiteralLanguage());
            result.put("direction", node.getLiteralBaseDirection() == null ? "" : node.getLiteralBaseDirection().direction());
        } else throw new IllegalArgumentException("Unsupported RDF node: " + node);
        return result;
    }

    private static Node node(JsonValue value) {
        JsonObject node = value.getAsObject();
        if (node.hasKey("iri")) return NodeFactory.createURI(node.get("iri").getAsString().value());
        if (node.hasKey("blank")) return NodeFactory.createBlankNode(node.get("blank").getAsString().value());
        if (node.hasKey("triple")) return NodeFactory.createTripleTerm(triple(node.get("triple").getAsArray()));
        String lex = node.get("lex").getAsString().value();
        String lang = node.get("lang").getAsString().value();
        String direction = node.get("direction").getAsString().value();
        if (!direction.isEmpty()) return NodeFactory.createLiteralDirLang(lex, lang, direction);
        if (!lang.isEmpty()) return NodeFactory.createLiteralLang(lex, lang);
        return NodeFactory.createLiteralDT(lex, TypeMapper.getInstance().getSafeTypeByName(node.get("datatype").getAsString().value()));
    }

    private static void verify(Path file, String expected) throws IOException {
        if (!hash(file).equals(expected)) throw new IllegalArgumentException("Snapshot checksum mismatch: " + file.getFileName());
    }

    private static String hash(Path file) throws IOException {
        try {
            MessageDigest digest = MessageDigest.getInstance("SHA-256");
            try (InputStream input = new DigestInputStream(Files.newInputStream(file), digest)) {
                input.transferTo(java.io.OutputStream.nullOutputStream());
            }
            return HexFormat.of().formatHex(digest.digest());
        } catch (NoSuchAlgorithmException ex) { throw new IllegalStateException(ex); }
    }
}
