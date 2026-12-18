package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestTBoxCompiler.PREFIXES;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;

import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.apache.jena.graph.GraphMemFactory;

public class TestPlanBundle {
    @TempDir Path temp;

    private Path generate() throws Exception {
        Path tbox = temp.resolve("input.ttl"), plans = temp.resolve("plans");
        Files.writeString(tbox, PREFIXES + ":Student rdfs:subClassOf :Person . :Person rdfs:subClassOf :Agent .");
        PlanGenerator.generate(tbox, plans);
        return plans;
    }

    @ParameterizedTest
    @ValueSource(strings = {"rules.jena", "rules.json", "plans.json", "tbox.ttl", "Student.rq", "Person.plan.json"})
    public void replacingAnyGeneratedInputFailsAtLoad(String name) throws Exception {
        Path directory = generate();
        Files.writeString(directory.resolve(name), Files.readString(directory.resolve(name)) + "\n");
        assertThrows(IllegalArgumentException.class, () -> PlanSet.read(directory));
    }

    @Test
    public void engineRejectsRulesFromAnotherBundleOrInAnotherOrder() throws Exception {
        Path directory = generate();
        PlanSet plans = PlanSet.read(directory);
        assertTrue(plans.verifiedBundle());
        var rules = Rule.parseRules(Files.readString(directory.resolve("rules.jena")));
        var abox = AnnotatedGraph.of(GraphMemFactory.createDefaultGraph(), AnnotatedGraph.PROB);
        assertDoesNotThrow(() -> new ProbMatEngine(plans, abox, rules));
        var reordered = new ArrayList<>(rules);
        Collections.reverse(reordered);
        assertThrows(IllegalArgumentException.class, () -> new ProbMatEngine(plans, abox, reordered));
        assertThrows(IllegalArgumentException.class, () -> new ProbMatEngine(plans.recordingAll(), abox, reordered));
        assertThrows(IllegalArgumentException.class, () -> new ProbMatEngine(plans, abox, rules.subList(0, 1)));
    }

    @Test
    public void bundlesWithAnUnknownSourceAreReadableButMarkedUnverified() throws Exception {
        Path directory = generate();
        Files.writeString(directory.resolve("source.json"), "{\"sha256\":\"unknown\"}");
        assertFalse(PlanSet.read(directory).verifiedBundle());
    }

    @Test
    public void fixedOntologyAssertionsArePartOfTheVerifiedBundle() throws Exception {
        Path tbox = temp.resolve("tbox.ttl"), out = temp.resolve("plans");
        Files.writeString(tbox, PREFIXES + ":A a owl:Class . :alice a :A .");
        PlanGenerator.generate(tbox, out);
        Files.writeString(out.resolve("background.nt"), "");
        assertThrows(IllegalArgumentException.class, () -> PlanSet.read(out));
    }
}
