package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.*;

import java.nio.file.Path;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.planner.PlanGenerator;

public class TestDatasetCheck {
    @TempDir Path temp;

    @Test
    public void serializedAnnotationFormsAgreeOnMaterializationAndProbability() throws Exception {
        Path input = Path.of("tools/owl2bench/fixtures/chain"), plans = temp.resolve("plans");
        PlanGenerator.generate(input.resolve("tbox.ttl"), plans);
        Map<String, Object> result = DatasetCheck.check(input, plans, 100);
        assertEquals("passed", result.get("status"));
        assertEquals(3, result.get("asserted_facts"));
        assertEquals(4, result.get("materialized_facts"));
        assertEquals(List.of(3, 0), result.get("annotation_a"));
        assertEquals(List.of(0, 3), result.get("annotation_b"));
        assertEquals(1.0, (Double)result.get("pr_cons"), 1e-12);
        for (Object value : (List<?>)result.get("values")) {
            Map<?, ?> row = (Map<?, ?>)value;
            String fact = (String)row.get("fact");
            double expected = fact.contains("#worksFor>") ? 0.5 : fact.contains("#partOf>") ? 0.8 : 0.52;
            assertEquals(expected, (Double)row.get("pr"), 1e-12, fact);
            assertEquals(expected, (Double)row.get("pr_given_cons"), 1e-12, fact);
        }
    }

    @Test
    public void aLimitedScanIsNotReportedAsComplete() throws Exception {
        Path input = Path.of("tools/owl2bench/fixtures/chain"), plans = temp.resolve("plans");
        PlanGenerator.generate(input.resolve("tbox.ttl"), plans);
        var result = DatasetCheck.check(input, plans, 1);
        assertEquals("checked_sample", result.get("status"));
        assertEquals(false, result.get("probability_scan_complete"));
        assertEquals(1, result.get("checked_facts"));
    }

    @Test
    public void boundedSelectionKeepsOriginOrderAndLexicalCandidates() throws Exception {
        Path input = temp.resolve("input"), plans = temp.resolve("plans");
        Files.createDirectory(input);
        String ns = "http://ex.org/o#", type = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
        Files.writeString(input.resolve("tbox.ttl"), "@prefix : <" + ns + "> . "
                + "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . :Student rdfs:subClassOf :Person .");
        var plain = new StringBuilder();
        var annotated = new StringBuilder();
        var events = new StringBuilder();
        for (int i = 19; i >= 0; i--) {
            String subject = "<" + ns + String.format(java.util.Locale.ROOT, "s%03d", i) + ">";
            List<String> terms = List.of(subject, "<" + type + ">", "<" + ns + "Student>");
            String triple = String.join(" ", terms);
            double probability = i % 2 == 0 ? 1 : .5;
            plain.append(triple).append(" .\n");
            annotated.append("<urn:event:").append(i).append("> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( ")
                    .append(triple).append(" )>> ; <http://ex.org/probmat#prob> ").append(probability).append(" .\n");
            events.append(DatasetCheck.json(Map.of("terms", terms, "probability", probability)).replace("\n", " ")).append('\n');
        }
        Files.writeString(input.resolve("abox.nt"), plain);
        Files.writeString(input.resolve("abox.ttl"), plain.toString() + annotated);
        Files.writeString(input.resolve("events.jsonl"), events);
        PlanGenerator.generate(input.resolve("tbox.ttl"), plans);
        var report = DatasetCheck.check(input, plans, 6);
        var actual = new ArrayList<String>();
        for (Object value : (List<?>)report.get("values")) actual.add((String)((Map<?, ?>)value).get("fact"));
        var expected = new ArrayList<String>();
        for (String[] pair : List.of(new String[]{"s000", "Student"}, new String[]{"s001", "Student"}, new String[]{"s000", "Person"},
                new String[]{"s002", "Student"}, new String[]{"s003", "Student"}, new String[]{"s001", "Person"})) {
            expected.add("<" + ns + pair[0] + "> <" + type + "> <" + ns + pair[1] + "> .");
        }
        assertEquals(expected, actual);
        assertEquals(40, report.get("planned_facts"));
        assertEquals(false, report.get("probability_scan_complete"));
    }
}
