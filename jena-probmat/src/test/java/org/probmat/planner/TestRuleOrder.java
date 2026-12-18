package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.probmat.planner.TestTBoxCompiler.PREFIXES;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.ClauseEntry;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * The rule bodies written for Jena: the RETE engine joins a body left to right on the variables bound so far, so every
 * pattern after the first must share a variable with an earlier one, also in the plans of an ordinary TBox, where a
 * class above the intersection of a class and an existential restriction has patterns that sort apart.
 */
public class TestRuleOrder {
    @TempDir Path temp;

    @Test
    void everyBodyPatternSharesAVariableWithAnEarlierOne() throws Exception {
        Files.writeString(temp.resolve("tbox.ttl"), PREFIXES + """
            [ a owl:Class ; owl:intersectionOf ( :Person [ a owl:Restriction ; owl:onProperty :takesCourse ; owl:someValuesFrom :Course ] ) ] rdfs:subClassOf :Student .
            [ a owl:Class ; owl:intersectionOf ( :Person [ a owl:Restriction ; owl:onProperty :headOf ; owl:someValuesFrom :Department ] ) ] rdfs:subClassOf :Chair .
            :takesCourse a owl:ObjectProperty . :headOf a owl:ObjectProperty .
            """);
        PlanGenerator.generate(temp.resolve("tbox.ttl"), temp.resolve("plans"));
        org.probmat.rete.OwlRlBuiltins.register();
        List<Rule> rules = Rule.parseRules(Files.readString(temp.resolve("plans").resolve("rules.jena")));
        int joined = 0;
        for (Rule rule : rules) {
            Set<Node> bound = new HashSet<>();
            int patterns = 0;
            for (ClauseEntry clause : rule.getBody()) {
                if (!(clause instanceof TriplePattern pattern)) continue;
                Set<Node> variables = new HashSet<>();
                for (Node node : List.of(pattern.getSubject(), pattern.getPredicate(), pattern.getObject())) {
                    if (node.isVariable()) variables.add(node);
                }
                if (patterns > 0 && !variables.isEmpty()) {
                    assertTrue(variables.stream().anyMatch(bound::contains), rule.toShortString());
                    joined++;
                }
                bound.addAll(variables);
                patterns++;
            }
        }
        assertTrue(joined >= 4, "the two defined classes give rules of three patterns each");
    }
}
