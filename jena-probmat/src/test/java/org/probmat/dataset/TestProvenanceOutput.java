package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.apache.jena.atlas.json.JSON;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.planner.PlanGenerator;
import org.probmat.query.QuerySnapshot;

public class TestProvenanceOutput {
    @TempDir Path temporary;

    @ParameterizedTest @ValueSource(strings = {"A", "B"})
    void nativeEntrypointsSaveUsableProvenanceWithoutQueryExport(String annotation) throws Exception {
        Path input = temporary.resolve("input"), plans = temporary.resolve("plans");
        Files.createDirectory(input);
        Path tbox = input.resolve("tbox.ttl");
        Files.writeString(tbox, "@prefix : <http://ex.org/o#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . :Student rdfs:subClassOf :Person .");
        PlanGenerator.generate(tbox, plans);
        Files.writeString(input.resolve("abox.ttl"), """
                @prefix : <http://ex.org/o#> .
                @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
                @prefix pm: <http://ex.org/probmat#> .
                :alice a :Student .
                _:p rdf:reifies <<( :alice a :Student )>> ; pm:prob 0.5 .
                """);
        Files.writeString(input.resolve("events.jsonl"), """
                {"terms":["<http://ex.org/o#alice>","<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>","<http://ex.org/o#Student>"],"probability":0.5}
                """);
        Path benchmark = temporary.resolve("benchmark");
        run("benchmark", BenchmarkRun.class.getName(), List.of(input.toString(), plans.toString(), benchmark.toString(),
                "plans", "100", "all", annotation));
        var result = JSON.parseAny(Files.readString(benchmark.resolve("result.json"))).getAsObject();
        assertEquals("complete", result.get("status").getAsString().value());
        assertEquals("probmat-pipeline", result.get("protocol").getAsString().value());
        assertTrue(result.get("provenance_s").getAsNumber().value().doubleValue() >= 0);
        assertEquals("provenance/snapshot.json", result.get("provenance").getAsString().value());
        assertEquals(2, Files.readAllLines(benchmark.resolve("values.jsonl")).size());
        assertEquals("materialized.ttl", result.get("turtle").getAsString().value());
        assertEquals("complete", result.get("turtle_status").getAsString().value());
        assertEquals(2, result.get("turtle_facts").getAsNumber().value().intValue());
        assertTrue(result.get("turtle_s").getAsNumber().value().doubleValue() >= 0);
        var turtle = org.apache.jena.riot.RDFParser.source(benchmark.resolve("materialized.ttl")).toGraph();
        var person = turtle.find(org.apache.jena.graph.Node.ANY, org.apache.jena.vocabulary.RDF.reifies.asNode(),
                org.apache.jena.graph.NodeFactory.createTripleTerm(org.apache.jena.graph.NodeFactory.createURI("http://ex.org/o#alice"),
                        org.apache.jena.vocabulary.RDF.type.asNode(), org.apache.jena.graph.NodeFactory.createURI("http://ex.org/o#Person")))
                .toList();
        assertEquals(1, person.size());
        var marginal = org.apache.jena.graph.NodeFactory.createURI(org.probmat.io.MaterializedTurtle.NS + "marginalProb");
        assertEquals(.5, ((Number) turtle.find(person.get(0).getSubject(), marginal, org.apache.jena.graph.Node.ANY)
                .next().getObject().getLiteralValue()).doubleValue(), 1e-12);
        Path inventory = temporary.resolve("inventory");
        run("inventory", FullRun.class.getName(), List.of(input.toString(), plans.toString(), annotation,
                "inventory", inventory.toString()));
        assertTrue(Files.exists(inventory.resolve("provenance-result.json")));
        Files.move(input, temporary.resolve("unavailable-input"));
        Files.move(plans, temporary.resolve("unavailable-plans"));
        for (Path output : List.of(benchmark, inventory)) {
            assertTrue(Files.exists(output.resolve("provenance/derivations.jsonl")));
            var loaded = QuerySnapshot.read(output.resolve("provenance"));
            var answer = loaded.query().evaluate("PREFIX : <http://ex.org/o#> ASK { :alice a :Student, :Person }").get(0);
            assertEquals(.5, answer.probability(), 1e-12);
            assertEquals(.5, answer.conditioned().orElseThrow(), 1e-12);
        }
    }

    private void run(String label, String main, List<String> args) throws Exception {
        Path log = temporary.resolve(label + ".log");
        var command = new java.util.ArrayList<>(List.of(Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "-Dprobmat.counter=none", "-cp", System.getProperty("java.class.path"), main));
        command.addAll(args);
        var process = new ProcessBuilder(command).redirectErrorStream(true).redirectOutput(log.toFile()).start();
        try {
            assertTrue(process.waitFor(60, TimeUnit.SECONDS), "Process timed out: " + label);
            assertEquals(0, process.exitValue(), Files.readString(log));
        } finally { process.destroyForcibly(); }
    }
}
