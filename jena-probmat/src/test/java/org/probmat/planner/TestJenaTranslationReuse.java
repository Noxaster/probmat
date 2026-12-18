package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;

import java.io.StringReader;
import java.util.ArrayList;
import java.util.List;

import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.rdf.model.ModelFactory;
import org.apache.jena.reasoner.FGraph;
import org.apache.jena.reasoner.rulesys.FBRuleInfGraph;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.reasoner.rulesys.impl.OWLRuleTranslationHook;
import org.junit.jupiter.api.Test;

public class TestJenaTranslationReuse {
    @Test public void owlHookIsNotACompleteForwardTboxCompiler() {
        var model = ModelFactory.createDefaultModel();
        model.read(new StringReader(TestTBoxCompiler.PREFIXES
                + ":Both owl:intersectionOf (:A :B) . :Student rdfs:subClassOf :Person . "
                + ":worksIn owl:propertyChainAxiom (:worksAt :locatedIn) ."), null, "TTL");
        List<Rule> captured = new ArrayList<>();
        var graph = new FBRuleInfGraph(new GenericRuleReasoner(List.of()), List.of(), null) {
            @Override public void addRuleDuringPrepare(Rule rule) { captured.add(rule); }
        };
        new OWLRuleTranslationHook().run(graph, new FGraph(model.getGraph()), GraphMemFactory.createDefaultGraph());
        assertEquals(3, captured.size());
        assertEquals(1, captured.stream().filter(Rule::isBackward).count());
        assertTrue(captured.stream().noneMatch(r -> r.toString().contains("worksIn") || r.toString().contains("Student")));
        var translated = TBoxCompiler.compile(model, TestTBoxCompiler.NS);
        assertEquals(5, translated.rules().size());
        assertTrue(translated.jenaRules().stream().noneMatch(Rule::isBackward));
        model.close();
    }
}
