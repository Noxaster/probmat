package org.probmat.controls;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.riot.out.NodeFmtLib;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.controls.CombinationRun.Combination;
import org.probmat.controls.CombinationRun.Settings;
import org.probmat.dataset.SmallDataset;
import org.probmat.io.AnnotatedGraph;
import org.probmat.planner.PlanGenerator;

/**
 * The command-line entry of {@link CombinationRun}: the fields of result.json in every mode, repeatable scores, the
 * two annotation forms, the refusal of an existing output and the status when the virtual derivations exceed their
 * limit. The input is the end-to-end instance of the mixed family with a chain of certain partOf edges added, and its
 * plans are generated into a verified bundle.
 */
public class TestCombinationEntry {
    static final String NS = "http://ex.org/o#";

    /** Three certain partOf edges in a chain; their closure pairs follow from the certain triples alone. */
    static final String CERTAIN = """
            :campus :partOf :district .
            << :campus :partOf :district >> pm:prob 1.0 .
            :district :partOf :country .
            << :district :partOf :country >> pm:prob 1.0 .
            :country :partOf :continent .
            << :country :partOf :continent >> pm:prob 1.0 .
            """;

    static final List<String> COMMON = List.of("protocol", "mode", "annotation", "status", "settings", "load_s",
            "asserted", "asserted_certain", "rules", "materialize_s", "total_s", "materializer", "inf_graph_class",
            "rules_fired", "materialized", "bottom_derived", "count_s", "heap_peak_after_gc_mb", "jvm",
            "system_properties", "input", "plans");
    static final List<String> CLOSURE = List.of("closure_rounds", "transitive_properties",
            "symmetric_transitive_properties", "materializer_profile");
    static final List<String> RECORD = List.of("freeze_s", "recorded_firings", "observed_firings", "recorded_triples");
    static final List<String> SCORES = List.of("certain_s", "certain_facts", "derivations_s", "facts",
            "certain_flagged", "firings_without_fact_head", "firings_of_certain_heads", "virtual_derivations",
            "certain_closure_pairs_not_expanded", "derivations_dropped_unknown_body", "derivations_dropped_head_in_body",
            "derivations_duplicate", "derivations_recorded_kept", "derivations_virtual_kept", "derivations_distinct",
            "body_members_stored", "body_members_certain_dropped", "propagate_s", "evaluations", "updates", "converged",
            "last_change", "facts_scored", "facts_at_one", "propagated_facts_at_one", "values_written", "values",
            "write_s");

    @TempDir
    static Path temp;
    static Path input;
    static Path plans;

    @BeforeAll
    static void fixture() throws Exception {
        input = Files.createDirectories(temp.resolve("input"));
        Path family = SmallDataset.familyDir("mixed");
        Files.copy(family.resolve("tbox.ttl"), input.resolve("tbox.ttl"));
        Files.writeString(input.resolve("abox.ttl"), Files.readString(family.resolve("end-to-end").resolve("abox.ttl"))
                + CERTAIN);
        AnnotatedGraph a = AnnotatedGraph.read(input.resolve("abox.ttl").toUri().toString());
        StringBuilder events = new StringBuilder();
        a.probabilities().forEach((t, p) -> events.append("{\"terms\": [")
                .append(CombinationRun.quote(NodeFmtLib.strNT(t.getSubject()))).append(", ")
                .append(CombinationRun.quote(NodeFmtLib.strNT(t.getPredicate()))).append(", ")
                .append(CombinationRun.quote(NodeFmtLib.strNT(t.getObject()))).append("], \"probability\": ")
                .append(p).append("}\n"));
        Files.writeString(input.resolve("events.jsonl"), events);
        Files.writeString(input.resolve("input.json"), "{\"fixture\": \"mixed/end-to-end and a certain partOf chain\"}\n");
        plans = temp.resolve("plans");
        PlanGenerator.generate(input.resolve("tbox.ttl"), plans);
    }

    static JsonObject result(Path out) throws IOException {
        return JSON.parse(Files.readString(out.resolve("result.json")));
    }

    static String string(JsonObject o, String key) {
        return o.get(key).getAsString().value();
    }

    static long number(JsonObject o, String key) {
        return o.get(key).getAsNumber().value().longValue();
    }

    static double real(JsonObject o, String key) {
        return o.get(key).getAsNumber().value().doubleValue();
    }

    /** The scores of values.jsonl by N-Triples text, in file order. */
    static Map<String, Double> values(Path out) throws IOException {
        Map<String, Double> m = new LinkedHashMap<>();
        for (String line : Files.readAllLines(out.resolve("values.jsonl"))) {
            JsonObject o = JSON.parse(line);
            m.put(string(o, "fact"), real(o, "score"));
        }
        return m;
    }

    static Map<String, Object> run(Path out, String annotation, String mode, Settings settings) throws Exception {
        return CombinationRun.run(input, plans, out, annotation, mode, settings);
    }

    @Test
    public void everyModeWritesACompleteResult() throws Exception {
        Long materialized = null;
        for (String mode : CombinationRun.MODES) {
            Path out = temp.resolve("fields-" + mode);
            Map<String, Object> returned = run(out, "A", mode, Settings.defaults().withValues(true));
            JsonObject r = result(out);
            assertEquals(returned.keySet(), r.keys(), mode + ": result.json has the fields of the returned map");
            List<String> expected = new ArrayList<>(COMMON);
            if (!mode.equals("stock")) {
                expected.addAll(CLOSURE);
            }
            if (Set.of("record", "max", "noisy-or").contains(mode)) {
                expected.addAll(RECORD);
            }
            if (Combination.of(mode) != null) {
                expected.addAll(SCORES);
            }
            for (String key : expected) {
                assertTrue(r.hasKey(key), mode + ": " + key);
            }
            assertEquals(CombinationRun.PROTOCOL, string(r, "protocol"));
            assertEquals(mode, string(r, "mode"));
            assertEquals("A", string(r, "annotation"));
            assertEquals("complete", string(r, "status"));
            assertEquals(17, number(r, "asserted"));
            assertEquals(3, number(r, "asserted_certain"));
            assertEquals(11, number(r, "rules"));
            JsonObject id = r.get("input").getAsObject();
            assertEquals(CombinationRun.sha256(input.resolve("input.json")), string(id, "input_json_sha256"));
            assertEquals("abox.ttl", string(id, "file"));
            assertEquals(CombinationRun.sha256(input.resolve("abox.ttl")), string(id, "file_sha256"));
            JsonObject files = r.get("plans").getAsObject().get("files_sha256").getAsObject();
            assertEquals(CombinationRun.sha256(plans.resolve("rules.jena")), string(files, "rules.jena"));
            assertEquals(CombinationRun.sha256(plans.resolve("plans.json")), string(files, "plans.json"));
            JsonObject jvm = r.get("jvm").getAsObject();
            assertTrue(jvm.hasKey("xmx") && jvm.hasKey("heap_max_mb") && jvm.hasKey("java.version"));
            long m = number(r, "materialized");
            if (materialized == null) {
                materialized = m;
            }
            assertEquals(materialized, m, mode + ": the same materialization");
            if (mode.equals("stock")) {
                assertTrue(string(r, "materializer").contains("GenericRuleReasoner"));
                assertTrue(string(r, "materializer").contains("FORWARD_RETE"));
                assertEquals("org.apache.jena.reasoner.rulesys.RETERuleInfGraph", string(r, "inf_graph_class"));
            } else {
                assertEquals("org.probmat.closure.TransitiveMaterializer", string(r, "materializer"));
                assertEquals(List.of(NS + "partOf"), r.get("transitive_properties").getAsArray().stream()
                        .map(v -> v.getAsString().value()).toList());
            }
            double phases = 0;
            for (String phase : List.of("load_s", "materialize_s", "freeze_s", "certain_s", "derivations_s",
                    "propagate_s")) {
                phases += r.hasKey(phase) ? real(r, phase) : 0;
            }
            assertTrue(real(r, "total_s") >= phases - 1e-6, mode + ": the total covers the phases");
            if (Combination.of(mode) == null) {
                assertFalse(r.hasKey("propagate_s"));
                assertFalse(Files.exists(out.resolve("values.jsonl")));
            } else {
                assertTrue(r.get("converged").getAsBoolean().value());
                assertEquals(6, number(r, "certain_facts"));
                assertEquals(6, number(r, "certain_closure_pairs_not_expanded"));
                assertEquals(m, number(r, "facts_scored"));
                assertEquals(m, number(r, "values_written"));
                Map<String, Double> values = values(out);
                assertEquals(m, values.size());
                assertEquals(1.0, values.get("<" + NS + "campus> <" + NS + "partOf> <" + NS + "continent> ."));
                assertTrue(values.get("<" + NS + "lab> <" + NS + "partOf> <" + NS + "continent> .") < 1.0);
            }
        }
    }

    @Test
    public void twoRunsGiveBitIdenticalScores() throws Exception {
        for (String mode : List.of("max", "noisy-or")) {
            Path first = temp.resolve("repeat-" + mode + "-1");
            Path second = temp.resolve("repeat-" + mode + "-2");
            run(first, "A", mode, Settings.defaults().withValues(true));
            run(second, "A", mode, Settings.defaults().withValues(true));
            assertEquals(-1L, Files.mismatch(first.resolve("values.jsonl"), second.resolve("values.jsonl")), mode);
        }
    }

    @Test
    public void bothAnnotationFormsGiveTheSameScores() throws Exception {
        for (String mode : List.of("max", "noisy-or")) {
            Path a = temp.resolve("form-" + mode + "-A");
            Path b = temp.resolve("form-" + mode + "-B");
            run(a, "A", mode, Settings.defaults().withValues(true));
            run(b, "B", mode, Settings.defaults().withValues(true));
            assertEquals("events.jsonl", string(result(b).get("input").getAsObject(), "file"));
            assertEquals(number(result(a), "asserted"), number(result(b), "asserted"));
            Map<String, Double> va = values(a);
            Map<String, Double> vb = values(b);
            assertEquals(va.keySet(), vb.keySet());
            va.forEach((fact, v) -> assertEquals(v, vb.get(fact), 1e-12, mode + " " + fact));
        }
    }

    @Test
    public void theCertainShortcutChangesNoScore() throws Exception {
        for (String mode : List.of("max", "noisy-or")) {
            Path on = temp.resolve("shortcut-" + mode + "-on");
            Path off = temp.resolve("shortcut-" + mode + "-off");
            run(on, "A", mode, Settings.defaults().withValues(true));
            run(off, "A", mode, Settings.defaults().withValues(true).withCertainShortcut(false));
            assertEquals(values(on), values(off), mode);
            assertEquals(0, number(result(off), "certain_closure_pairs_not_expanded"));
            assertTrue(result(off).get("certain_facts").isNull());
        }
    }

    @Test
    public void anExistingOutputIsRefused() throws Exception {
        Path out = Files.createDirectories(temp.resolve("exists"));
        Files.writeString(out.resolve("keep.txt"), "kept");
        assertThrows(IllegalArgumentException.class, () -> run(out, "A", "plain", Settings.defaults()));
        assertThrows(IllegalArgumentException.class, () -> CombinationRun.main(new String[] {input.toString(),
                plans.toString(), out.toString(), "A", "noisy-or"}));
        try (Stream<Path> files = Files.list(out)) {
            assertEquals(List.of(out.resolve("keep.txt")), files.toList());
        }
        Path file = Files.writeString(temp.resolve("exists.txt"), "kept");
        assertThrows(IllegalArgumentException.class, () -> run(file, "A", "plain", Settings.defaults()));
        assertEquals("kept", Files.readString(file));
        Path fresh = temp.resolve("never-created");
        assertThrows(IllegalArgumentException.class, () -> run(fresh, "C", "plain", Settings.defaults()));
        assertThrows(IllegalArgumentException.class, () -> run(fresh, "A", "lineage", Settings.defaults()));
        assertThrows(IllegalArgumentException.class, () -> CombinationRun.main(new String[] {input.toString()}));
        assertFalse(Files.exists(fresh));
    }

    @Test
    public void mainReadsItsSettingsFromSystemProperties() throws Exception {
        Path out = temp.resolve("main-record-B");
        CombinationRun.main(new String[] {input.toString(), plans.toString(), out.toString(), "B", "record"});
        assertEquals("complete", string(result(out), "status"));
        assertEquals("record", string(result(out), "mode"));
        List<String> keys = List.of("combination.eps", "combination.maxUpdates", "combination.maxVirtual",
                "combination.certainShortcut", "combination.values");
        try {
            System.setProperty("combination.eps", "1e-9");
            System.setProperty("combination.maxUpdates", "1000");
            System.setProperty("combination.maxVirtual", "7");
            System.setProperty("combination.certainShortcut", "false");
            System.setProperty("combination.values", "true");
            assertEquals(new Settings(1e-9, 1000, 7, false, true), Settings.fromSystemProperties());
        } finally {
            keys.forEach(System::clearProperty);
        }
        assertEquals(Settings.defaults(), Settings.fromSystemProperties());
    }

    @Test
    public void exceedingTheVirtualLimitIsReportedNotThrown() throws Exception {
        for (String mode : List.of("max", "noisy-or")) {
            Path out = temp.resolve("cap-" + mode);
            Map<String, Object> returned = run(out, "A", mode, Settings.defaults().withMaxVirtual(0).withValues(true));
            assertEquals("virtual_cap_exceeded", returned.get("status"));
            JsonObject r = result(out);
            assertEquals("virtual_cap_exceeded", string(r, "status"));
            for (String key : List.of("load_s", "materialize_s", "freeze_s", "certain_s", "derivations_s", "total_s",
                    "recorded_firings", "materialized", "virtual_derivations", "virtual_cap_property")) {
                assertTrue(r.hasKey(key), mode + ": " + key);
            }
            assertEquals(1, number(r, "virtual_derivations"));
            assertEquals(NS + "partOf", string(r, "virtual_cap_property"));
            assertFalse(r.hasKey("propagate_s"));
            assertFalse(r.hasKey("error"));
            assertFalse(Files.exists(out.resolve("values.jsonl")));
        }
    }
}
