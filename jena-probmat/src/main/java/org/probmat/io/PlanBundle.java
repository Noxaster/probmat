package org.probmat.io;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.List;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.reasoner.rulesys.Rule;

/** Checks that the files of a generated plan bundle still belong together. */
public final class PlanBundle {
    private PlanBundle() {}

    public static String sha256(byte[] bytes) {
        try { return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes)); }
        catch (NoSuchAlgorithmException ex) { throw new IllegalStateException(ex); }
    }

    public static String rulesDigest(List<Rule> rules) {
        StringBuilder text = new StringBuilder();
        for (Rule rule : rules) text.append(rule.toString()).append('\n');
        return sha256(text.toString().getBytes(StandardCharsets.UTF_8));
    }

    /** Returns the expected ordered rule digest, or null for a bundle without a versioned manifest. */
    public static String verify(Path directory) {
        org.probmat.rete.OwlRlBuiltins.register();
        Path manifest = directory.resolve("source.json");
        if (!Files.exists(manifest)) return null;
        try {
            JsonObject source = JSON.parseAny(Files.readString(manifest)).getAsObject();
            if (!source.hasKey("bundle_version")) return null;
            if (source.get("bundle_version").getAsNumber().value().intValue() != 1) {
                throw new IllegalArgumentException("Unsupported plan bundle version");
            }
            JsonObject files = source.get("files_sha256").getAsObject();
            for (String required : List.of("tbox.ttl", "rules.json", "rules.jena", "plans.json")) {
                if (!files.hasKey(required)) throw new IllegalArgumentException("Plan manifest omits " + required);
            }
            for (String name : files.keys()) {
                if (name.contains("/") || name.contains("\\") || name.equals(".") || name.equals("..")
                        || name.contains(":")) throw new IllegalArgumentException("Invalid plan bundle filename: " + name);
                String expected = files.get(name).getAsString().value();
                if (!expected.equals(sha256(Files.readAllBytes(directory.resolve(name))))) {
                    throw new IllegalArgumentException("Plan bundle checksum mismatch: " + name);
                }
            }
            JsonObject plans = JSON.parseAny(Files.readString(directory.resolve("plans.json"))).getAsObject();
            if (plans.hasKey("equality_variant")) {
                if (!plans.get("equality_variant").getAsString().value().equals("equality-plans.json")) throw new IllegalArgumentException("Invalid equality plan filename");
                for (String name : List.of("equality-plans.json", "equality-rules.jena", "equality-background.nt")) {
                    if (!files.hasKey(name)) throw new IllegalArgumentException("Plan manifest omits " + name);
                }
                JsonObject equality = JSON.parseAny(Files.readString(directory.resolve("equality-plans.json"))).getAsObject().get("relations").getAsObject();
                for (String relation : equality.keys()) for (String field : List.of("query", "plan_file")) {
                    JsonObject info = equality.get(relation).getAsObject();
                    if (info.hasKey(field) && !files.hasKey(info.get(field).getAsString().value())) throw new IllegalArgumentException("Equality plan manifest omits " + field);
                }
            }
            if (plans.hasKey("background") && !files.hasKey(plans.get("background").getAsString().value())) {
                throw new IllegalArgumentException("Plan manifest omits background facts");
            }
            JsonObject relations = plans.get("relations").getAsObject();
            for (String relation : relations.keys()) {
                JsonObject info = relations.get(relation).getAsObject();
                for (String field : List.of("query", "plan_file")) {
                    if (info.hasKey(field) && !files.hasKey(info.get(field).getAsString().value())) {
                        throw new IllegalArgumentException("Plan manifest omits " + field + " for " + relation);
                    }
                }
            }
            String digest = rulesDigest(Rule.parseRules(Files.readString(directory.resolve("rules.jena"))));
            if (!digest.equals(source.get("rules_digest").getAsString().value())) {
                throw new IllegalArgumentException("Plan bundle rule digest mismatch");
            }
            return digest;
        } catch (IOException ex) {
            throw new UncheckedIOException("Cannot read complete plan bundle: " + directory, ex);
        }
    }
}
