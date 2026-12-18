package org.probmat.query;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.query.TestMaterializedQuery.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import java.util.stream.Stream;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.io.ProvenanceBundle;
import org.probmat.plan.PlanSet;
import org.probmat.planner.PlanGenerator;

public class TestProvenanceBundle {
    @TempDir Path temporary;

    static Stream<Instance> families() { return TestQuerySnapshot.families(); }

    private static AnnotatedGraph annotated(Instance instance, int format) {
        Graph graph = GraphMemFactory.createDefaultGraph();
        int index = 0;
        for (var entry : instance.truth().aboxProb().entrySet()) {
            boolean direct = format == 1 || format == 2 && index % 2 == 0;
            annotate(graph, entry.getKey(), entry.getValue(), direct);
            if (format == 3) {
                annotate(graph, entry.getKey(), entry.getValue(), true);
                annotate(graph, entry.getKey(), entry.getValue(), false);
            }
            index++;
        }
        return AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
    }

    @ParameterizedTest(name = "provenance across four annotation forms: {0}")
    @MethodSource("families")
    void savedProofsAndRestoredProbabilitiesMatchTheOracle(Instance instance) throws Exception {
        for (int format = 0; format < 4; format++) {
            var input = annotated(instance, format);
            var engine = new ProbMatEngine(PlanSet.read(plans(instance)), input,
                    Rule.parseRules(Files.readString(plans(instance).resolve("rules.jena"))));
            Path output = temporary.resolve("provenance-" + format);
            int firings = engine.recorder().log().firingCount();
            ProvenanceBundle.write(plans(instance), input, engine, output);
            assertEquals(firings, engine.recorder().log().firingCount());
            var manifest = JSON.parseAny(Files.readString(output.resolve("snapshot.json"))).getAsObject();
            assertEquals("probmat-provenance", manifest.get("format").getAsString().value());
            assertEquals("rematerialize-original-events", manifest.get("recovery").getAsString().value());
            try (var lines = Files.lines(output.resolve("materialized.jsonl"))) {
                assertEquals(engine.graph().size(), lines.count());
            }
            var ids = new HashSet<Integer>();
            for (String line : Files.readAllLines(output.resolve("dictionary.jsonl"))) {
                var row = JSON.parseAny(line).getAsObject();
                assertTrue(ids.add(row.get("id").getAsNumber().value().intValue()));
                assertEquals(3, row.get("triple").getAsArray().size());
            }
            var rules = new HashSet<Integer>();
            for (String line : Files.readAllLines(output.resolve("rules.jsonl")))
                rules.add(JSON.parseAny(line).getAsObject().get("id").getAsNumber().value().intValue());
            int proofs = 0;
            for (String line : Files.readAllLines(output.resolve("derivations.jsonl"))) {
                var proof = JSON.parseAny(line).getAsObject();
                assertTrue(ids.contains(proof.get("head").getAsNumber().value().intValue()));
                assertTrue(rules.contains(proof.get("rule").getAsNumber().value().intValue()));
                for (var id : proof.get("body").getAsArray()) assertTrue(ids.contains(id.getAsNumber().value().intValue()));
                proofs++;
            }
            assertEquals(firings, proofs);
            var loaded = ProvenanceBundle.read(output);
            assertTrue(loaded.engine().graph().isIsomorphicWith(engine.graph()));
            assertTrue(loaded.metadata().isIsomorphicWith(MaterializedQuery.metadata(input)));
            var query = new MaterializedQuery(loaded.engine());
            for (var fact : instance.truth().facts().values()) {
                assertEquals(fact.pr(), loaded.engine().probability(loaded.lineage(fact.triple())), EPS);
                var answer = query.facts(List.of(List.of(fact.triple(), fact.triple())));
                assertEquals(fact.pr(), answer.probability(), EPS);
                if (fact.prCond() == null) assertTrue(answer.conditioned().isEmpty());
                else assertEquals(fact.prCond(), answer.conditioned().orElseThrow(), EPS);
            }
        }
    }

    @Test
    void movedBundleRecoversUnrecordedSafeProofsWithoutTheOriginalInputs() throws Exception {
        Path tbox = temporary.resolve("tbox.ttl"), plans = temporary.resolve("plans");
        Files.writeString(tbox, "@prefix : <http://ex.org/o#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . :Student rdfs:subClassOf :Person .");
        PlanGenerator.generate(tbox, plans);
        Graph graph = GraphMemFactory.createDefaultGraph();
        annotate(graph, type("alice", "Student"), .5, true);
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        var engine = new ProbMatEngine(PlanSet.read(plans), input, Rule.parseRules(Files.readString(plans.resolve("rules.jena"))));
        Path output = temporary.resolve("original"), moved = temporary.resolve("moved");
        ProvenanceBundle.write(plans, input, engine, output);
        Files.move(output, moved);
        Files.move(plans, temporary.resolve("unavailable-plans"));
        Files.delete(tbox);
        graph.clear();
        var loaded = ProvenanceBundle.read(moved);
        assertEquals(.5, loaded.engine().probability(loaded.lineage(type("alice", "Person"))), EPS);
        var answer = QuerySnapshot.read(moved).query().facts(List.of(List.of(type("alice", "Student"), type("alice", "Person"))));
        assertEquals(.5, answer.probability(), EPS);
    }

    @Test
    void modifiedProofsAndIncompleteManifestsAreRejected() throws Exception {
        Instance instance = new Instance("running", "paper");
        var input = annotated(instance, 0);
        var engine = new ProbMatEngine(PlanSet.read(plans(instance)), input,
                Rule.parseRules(Files.readString(plans(instance).resolve("rules.jena"))));
        for (String changed : List.of("materialized.jsonl", "dictionary.jsonl", "derivations.jsonl", "rules.jsonl", "omitted")) {
            Path output = temporary.resolve(changed);
            ProvenanceBundle.write(plans(instance), input, engine, output);
            if (changed.equals("omitted")) {
                var manifest = JSON.parseAny(Files.readString(output.resolve("snapshot.json"))).getAsObject();
                manifest.get("materialization").getAsObject().get("files_sha256").getAsObject().remove("derivations.jsonl");
                Files.writeString(output.resolve("snapshot.json"), JSON.toString(manifest));
            } else Files.writeString(output.resolve(changed), "changed");
            assertThrows(IllegalArgumentException.class, () -> ProvenanceBundle.read(output));
            assertThrows(IllegalArgumentException.class, () -> ProvenanceBundle.write(plans(instance), input, engine, output));
        }
    }
}
