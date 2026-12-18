package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestOwl2BenchCompatibility.*;
import static org.probmat.planner.TestTBoxCompiler.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestBenchmarkModes {
    @TempDir Path temporary;

    @ParameterizedTest @EnumSource(Annotation.class)
    void lineageControlPreservesAllAnnotationForms(Annotation mode) throws Exception {
        Path tbox = temporary.resolve("tbox.ttl"), bundle = temporary.resolve("plans");
        Files.writeString(tbox, PREFIXES + ":Student rdfs:subClassOf :Person . :r a owl:TransitiveProperty .");
        PlanGenerator.generate(tbox, bundle);
        var graph = GraphMemFactory.createDefaultGraph();
        Triple student = Triple.create(NodeFactory.createURI(NS + "alice"), RDF.type.asNode(), NodeFactory.createURI(NS + "Student"));
        Triple person = Triple.create(student.getSubject(), RDF.type.asNode(), NodeFactory.createURI(NS + "Person"));
        annotate(graph, student, .5, mode);
        annotate(graph, triple("a", "r", "b"), .5, mode);
        annotate(graph, triple("b", "r", "c"), .8, mode);
        String previous = System.getProperty("probmat.execution");
        try {
            for (String execution : List.of("plans", "lineage")) {
                System.setProperty("probmat.execution", execution);
                var engine = new ProbMatEngine(PlanSet.read(bundle), AnnotatedGraph.of(graph, AnnotatedGraph.PROB), Rule.parseRules(Files.readString(bundle.resolve("rules.jena"))));
                assertEquals(.5, engine.probability(person), 1e-12);
                assertEquals(.4, engine.probability(triple("a", "r", "c")), 1e-12);
                assertEquals(1, engine.consistency());
                if (execution.equals("lineage")) assertEquals("lineage_control", engine.route(person));
            }
        } finally {
            if (previous == null) System.clearProperty("probmat.execution"); else System.setProperty("probmat.execution", previous);
        }
    }
}
