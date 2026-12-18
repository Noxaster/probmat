package org.probmat.query;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.query.TestMaterializedQuery.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.concurrent.TimeUnit;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.io.AnnotatedGraph;
import org.probmat.planner.PlanGenerator;

public class TestQuerySnapshot {
    @TempDir Path temporary;

    static Stream<Instance> families() {
        return SmallDataset.instances().stream().collect(Collectors.toMap(Instance::family, i -> i, (a, b) -> a)).values().stream();
    }

    @ParameterizedTest(name = "snapshot annotation forms: {0}")
    @MethodSource("families")
    public void reloadPreservesAllRoutesAndBothAnnotationForms(Instance instance) throws Exception {
        for (int format = 0; format < 3; format++) {
            var input = input(instance, format);
            Path snapshot = temporary.resolve("snapshot-" + format);
            QuerySnapshot.write(plans(instance), input, snapshot);
            Path moved = temporary.resolve("moved-" + format);
            Files.move(snapshot, moved);
            var loaded = QuerySnapshot.read(moved);
            assertTrue(MaterializedQuery.metadata(input).isIsomorphicWith(loaded.metadata()));
            for (var fact : instance.truth().facts().values()) {
                var answer = loaded.query().facts(List.of(List.of(fact.triple(), fact.triple())));
                assertEquals(fact.pr(), answer.probability(), EPS, fact.triple().toString());
                if (fact.prCond() == null) assertTrue(answer.conditioned().isEmpty());
                else assertEquals(fact.prCond(), answer.conditioned().orElseThrow(), EPS, fact.triple().toString());
            }
        }
    }

    @Test
    public void rdfTermsAndBlankNodeIdentitySurviveWithoutTheOriginalInputs() throws Exception {
        Path tbox = temporary.resolve("tbox.ttl");
        Files.writeString(tbox, "@prefix : <http://ex.org/o#> . @prefix owl: <http://www.w3.org/2002/07/owl#> . :p a owl:ObjectProperty .");
        Path plans = temporary.resolve("plans");
        PlanGenerator.generate(tbox, plans);
        Graph graph = GraphMemFactory.createDefaultGraph();
        Node subject = NodeFactory.createBlankNode("shared-subject");
        List<Node> objects = List.of(iri("object"), NodeFactory.createBlankNode("shared-object"),
                NodeFactory.createLiteralString("text\nwith \"quotes\""), NodeFactory.createLiteralLang("Bonjour", "fr"),
                NodeFactory.createLiteralDT("01", XSDDatatype.XSDinteger), NodeFactory.createLiteralDT("1", XSDDatatype.XSDinteger),
                NodeFactory.createLiteralDirLang("مرحبا", "ar", "rtl"));
        for (Node object : objects) {
            Triple fact = Triple.create(subject, iri("p"), object);
            annotate(graph, fact, .5, true);
            annotate(graph, fact, .5, false);
        }
        var input = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        Path snapshot = temporary.resolve("snapshot");
        QuerySnapshot.write(plans, input, snapshot);
        Files.move(plans, temporary.resolve("unavailable-plans"));
        Files.delete(tbox);
        graph.clear();
        var loaded = QuerySnapshot.read(snapshot);
        for (Node object : objects) {
            Triple fact = Triple.create(subject, iri("p"), object);
            assertEquals(.5, loaded.query().facts(List.of(List.of(fact))).probability(), EPS);
            assertTrue(loaded.metadata().contains(NodeFactory.createTripleTerm(fact), AnnotatedGraph.PROB, Node.ANY));
        }
        assertEquals(.25, loaded.query().facts(List.of(List.of(Triple.create(subject, iri("p"), objects.get(4)),
                Triple.create(subject, iri("p"), objects.get(5))))).probability(), EPS);
        assertEquals(1 - Math.pow(.5, objects.size()), loaded.query().evaluate(PREFIX + "ASK { ?s :p ?o }").get(0).probability(), EPS);
    }

    @Test
    public void snapshotRejectsChangedFilesVersionsAndMissingPlanChecksums() throws Exception {
        Instance instance = new Instance("running", "paper");
        for (String changed : List.of("events.jsonl", "metadata.jsonl", "plans/rules.jena", "plans/plans.json", "version", "omitted")) {
            Path snapshot = temporary.resolve(changed.replace('/', '-'));
            QuerySnapshot.write(plans(instance), input(instance, 2), snapshot);
            if (changed.equals("version") || changed.equals("omitted")) {
                var manifest = JSON.parseAny(Files.readString(snapshot.resolve("snapshot.json"))).getAsObject();
                if (changed.equals("version")) manifest.put("version", 200);
                else manifest.get("plan_files_sha256").getAsObject().remove("rules.jena");
                Files.writeString(snapshot.resolve("snapshot.json"), JSON.toString(manifest));
            } else Files.writeString(snapshot.resolve(changed), "changed");
            assertThrows(IllegalArgumentException.class, () -> QuerySnapshot.read(snapshot), changed);
        }
        Path snapshot = temporary.resolve("existing");
        QuerySnapshot.write(plans(instance), input(instance, 0), snapshot);
        assertThrows(IllegalArgumentException.class, () -> QuerySnapshot.write(plans(instance), input(instance, 1), snapshot));
    }

    @Test
    public void theCliLoadsAQueryInANewJvm() throws Exception {
        Instance instance = new Instance("mixed", "end-to-end");
        Path snapshot = temporary.resolve("snapshot");
        Path query = temporary.resolve("query.rq");
        QuerySnapshot.write(plans(instance), input(instance, 2), snapshot);
        Files.writeString(query, PREFIX + "SELECT ?x { ?x a :Employed, :PubliclyFunded }");
        Path output = temporary.resolve("output.json"), error = temporary.resolve("stderr.txt");
        String java = Path.of(System.getProperty("java.home"), "bin", "java").toString();
        Process process = new ProcessBuilder(java, "-Dprobmat.counter.disabled=true", "-cp", System.getProperty("java.class.path"),
                QueryCli.class.getName(), "query", snapshot.toString(), query.toString())
                .redirectOutput(output.toFile()).redirectError(error.toFile()).start();
        try {
            assertTrue(process.waitFor(30, TimeUnit.SECONDS), "query process exceeded 30 seconds");
            assertEquals(0, process.exitValue(), Files.readString(error));
            var results = JSON.parseAny(Files.readString(output)).getAsArray();
            assertEquals(1, results.size());
            var row = results.get(0).getAsObject();
            assertEquals(.4032, row.get("pr").getAsNumber().value().doubleValue(), EPS);
            assertEquals(72.0 / 215, row.get("pr_given_cons").getAsNumber().value().doubleValue(), EPS);
        } finally { process.destroyForcibly(); }
    }

    @Test
    public void aboxEqualityKeepsItsPairedRulesAfterReload() throws Exception {
        var fixture = new TestMaterializedQuery();
        fixture.temporary = temporary;
        Path plans = fixture.studentPlans();
        for (int format = 0; format < 3; format++) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            Triple same = Triple.create(iri("alice"), NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs"), iri("alicia"));
            annotate(graph, type("alice", "Student"), .5, format != 0);
            annotate(graph, same, .6, format != 0);
            if (format == 2) annotate(graph, same, .6, false);
            Path snapshot = temporary.resolve("equality-" + format);
            QuerySnapshot.write(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB), snapshot);
            var loaded = QuerySnapshot.read(snapshot);
            assertEquals(.3, loaded.query().evaluate(PREFIX + "ASK { :alice a :Student . :alicia a :Person }")
                    .get(0).probability(), EPS);
        }
    }
}
