package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.RuleModel.*;

import java.io.StringReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.apache.jena.rdf.model.ModelFactory;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import org.probmat.plan.PlanSet;

public class TestTBoxCompiler {
    static final String NS = "http://ex.org/o#";
    static final String PREFIXES = "@prefix : <" + NS + "> . @prefix owl: <http://www.w3.org/2002/07/owl#> . "
            + "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> . ";
    @TempDir Path temp;

    static Ontology compile(String text) {
        var model = ModelFactory.createDefaultModel();
        try {
            model.read(new StringReader(PREFIXES + text), null, "TTL");
            return TBoxCompiler.compile(model, NS);
        } finally { model.close(); }
    }

    @Test public void subclassChainAndDisjointnessProduceForwardRules() {
        Ontology o = compile(":Student rdfs:subClassOf :Person . :worksIn owl:propertyChainAxiom (:worksAt :locatedIn) . :Student owl:disjointWith :Retired .");
        assertEquals(3, o.rules().size());
        assertEquals(3, o.jenaRules().size());
        assertTrue(o.jenaRules().stream().noneMatch(r -> r.isBackward()));
        assertTrue(o.rules().stream().anyMatch(r -> r.head().relation().equals(BOT)));
    }

    @Test public void tboxIsRequiredAndRuleFilesCannotOverrideIt() throws Exception {
        Files.writeString(temp.resolve("rules.json"), "invalid and unrelated rules");
        assertThrows(IllegalArgumentException.class, () -> PlanGenerator.generate(temp.resolve("missing.ttl"), temp.resolve("missing-out")));
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, PREFIXES + ":Student rdfs:subClassOf :Person .");
        Path out = temp.resolve("plans");
        PlanGenerator.generate(tbox, out);
        assertEquals(java.util.Set.of("Student", "Person"), PlanSet.read(out).relations().keySet());
        assertEquals(1, org.apache.jena.reasoner.rulesys.Rule.parseRules(Files.readString(out.resolve("rules.jena"))).size());
        assertThrows(IllegalArgumentException.class, () -> PlanGenerator.generate(tbox, out));
    }

    @Test public void declarationsWithoutRulesStillHavePlans() throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, PREFIXES + ":Student a owl:Class . :worksAt a owl:ObjectProperty .");
        Path out = temp.resolve("plans");
        PlanGenerator.generate(tbox, out);
        assertEquals(2, PlanSet.read(out).relations().size());
        assertTrue(PlanSet.read(out).relations().values().stream().allMatch(r -> r.kind() == PlanSet.Kind.SAFE));
    }

    @Test public void restrictionsAndLongChainsKeepTheirTerms() {
        Ontology o = compile(":A rdfs:subClassOf [ owl:onProperty :R ; owl:hasValue :fixed ] . "
                + ":Q owl:propertyChainAxiom (:p0 :p1 :p2 :p3 :p4 :p5 :p6 :p7 :p8 :p9) .");
        assertEquals(2, o.rules().size());
        RuleSpec chain = o.rules().stream().filter(r -> r.head().relation().equals("Q")).findFirst().orElseThrow();
        assertEquals(10, chain.body().size());
        assertTrue(o.jenaText().contains("<" + NS + "fixed>"));
    }

    @Test public void outputNamesAreSafeOnCaseInsensitiveFilesystems() throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, PREFIXES + ":A a owl:Class . :a a owl:Class . :NUL a owl:Class .");
        Path out = temp.resolve("plans"); PlanGenerator.generate(tbox, out);
        var plans = PlanSet.read(out);
        assertEquals(3, plans.relations().size());
        var names = plans.relations().keySet().stream().map(r -> plans.planFile(r).getFileName().toString().toLowerCase(java.util.Locale.ROOT)).toList();
        assertEquals(3, new java.util.HashSet<>(names).size());
        for (String r : plans.relations().keySet()) assertTrue(Files.isRegularFile(plans.planFile(r)));
    }

    @Test public void defaultNamespaceIsConfigurableByTheTbox() throws Exception {
        Path tbox = temp.resolve("tbox.ttl");
        Files.writeString(tbox, PREFIXES.replace(NS, "urn:example:") + ":Student rdfs:subClassOf :Person .");
        Path out = temp.resolve("plans"); PlanGenerator.main(new String[] {tbox.toString(), out.toString()});
        var plans = PlanSet.read(out);
        assertEquals("urn:example:", plans.namespace());
        assertEquals("urn:example:Person", plans.relations().get("Person").node().getURI());
        assertTrue(Files.readString(out.resolve("Person.rq")).contains("<urn:example:Student>"));
    }

    @ParameterizedTest
    @ValueSource(strings = {
        ":A rdfs:subClassOf [ owl:onProperty :R ; owl:someValuesFrom :B ] .",
        ":A rdfs:subClassOf [ owl:intersectionOf (:B [ owl:onProperty :R ; owl:someValuesFrom :C ]) ] .",
        ":A rdfs:subClassOf [ owl:onProperty :R ; owl:someValuesFrom <http://www.w3.org/2001/XMLSchema#integer> ] .",
        ":A owl:equivalentClass [ owl:unionOf (:B :C) ] .",
        ":A owl:imports <http://example.org/external> .",
        ":Q owl:propertyChainAxiom _:list . _:list rdf:first :R ; rdf:rest _:list .",
        ":A rdfs:subClassOf [ owl:onProperty :R ; owl:maxCardinality 2 ] ."
    })
    public void incompleteOrMalformedOntologiesFailExplicitly(String text) {
        assertThrows(IllegalArgumentException.class, () -> compile(text));
    }

    @Test public void allDisjointExpressionsAndNothingProduceBottom() {
        Ontology o = compile("[] a owl:AllDisjointClasses ; owl:members (:C [ owl:intersectionOf (:A :B) ]) . :D rdfs:subClassOf owl:Nothing .");
        QueryRewriter rewriter = new QueryRewriter(o.rules());
        assertTrue(rewriter.entailsBottom(cq(List.of(new Atom("D", "?x")))));
        assertTrue(rewriter.entailsBottom(cq(List.of(new Atom("A", "?x"), new Atom("B", "?x"), new Atom("C", "?x")))));
        assertFalse(rewriter.entailsBottom(cq(List.of(new Atom("A", "?x"), new Atom("C", "?x")))));
    }
}
