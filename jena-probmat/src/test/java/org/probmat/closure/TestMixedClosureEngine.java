package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Random;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Estimate;

/**
 * The engine on a closure family with mixed edges: pp is symmetric, pp and pd are subproperties of
 * path, and path is transitive but not symmetric. Each pp edge is one asserted triple, so its two arcs of path are one
 * undirected edge, and every pair of path, (x, x) included, takes the two-terminal reliability of the mixed graph,
 * not the path lineage. The values are those of the enumeration of the worlds of the asserted triples.
 */
public class TestMixedClosureEngine {
    static final String O = "http://ex.org/o#";
    static final String I = "http://ex.org/i#";

    static final String RULES = String.join("\n",
            "[r0: (?x <" + O + "pp> ?y) -> (?y <" + O + "pp> ?x)]",
            "[r1: (?x <" + O + "pp> ?y) -> (?x <" + O + "path> ?y)]",
            "[r2: (?x <" + O + "pd> ?y) -> (?x <" + O + "path> ?y)]",
            "[r3: (?x <" + O + "path> ?y) (?y <" + O + "path> ?z) -> (?x <" + O + "path> ?z)]");

    static final String PLANS = """
            {"namespace": "http://ex.org/o#", "groups": [], "record": ["path", "pd", "pp"],
             "record_plans": ["path", "pd", "pp"],
             "relations": {
              "path": {"arity": 2, "level": "L2", "plan": "closure", "symmetric": false, "transitive": true,
                       "touched_groups": []},
              "pd": {"arity": 2, "level": "L0", "plan": "lineage", "symmetric": false, "transitive": false,
                     "touched_groups": []},
              "pp": {"arity": 2, "level": "L0", "plan": "lineage", "symmetric": true, "transitive": false,
                     "touched_groups": []}}}
            """;

    @TempDir
    static Path tmp;

    static Node individual(int i) {
        return NodeFactory.createURI(I + "n" + i);
    }

    @Test
    public void everyPairOfTheMixedClosureIsATwoTerminalReliability() throws IOException {
        Path plans = Files.createDirectories(tmp.resolve("plans"));
        Files.writeString(plans.resolve("plans.json"), PLANS);
        List<Rule> rules = Rule.parseRules(RULES);
        Random rnd = new Random(71);
        int pairs = 0;
        int selfPairs = 0;
        for (int round = 0; round < 25; round++) {
            TestClosureLineage.Instance inst = TestClosureLineage.random(rnd);
            StringBuilder ttl = new StringBuilder();
            for (Map.Entry<Triple, Double> f : inst.asserted().entrySet()) {
                String s = "<" + I + "n" + TestClosureLineage.index(f.getKey().getSubject()) + ">";
                String p = "<" + O + (f.getKey().getPredicate().getURI().endsWith("pp") ? "pp" : "pd") + ">";
                String o = "<" + I + "n" + TestClosureLineage.index(f.getKey().getObject()) + ">";
                ttl.append(s).append(' ').append(p).append(' ').append(o).append(" .\n");
                ttl.append("<< ").append(s).append(' ').append(p).append(' ').append(o)
                        .append(" >> <http://ex.org/probmat#prob> ").append(f.getValue()).append(" .\n");
            }
            Path abox = tmp.resolve("abox-" + round + ".ttl");
            Files.writeString(abox, ttl);
            ProbMatEngine e = new ProbMatEngine(PlanSet.read(plans), AnnotatedGraph.read(abox.toString()), rules);
            double[][] expected = TestClosureLineage.enumerate(inst);
            Node path = NodeFactory.createURI(O + "path");
            for (int x = 0; x < inst.n(); x++) {
                for (int z = 0; z < inst.n(); z++) {
                    Triple t = Triple.create(individual(x), path, individual(z));
                    if (!e.graph().contains(t)) {
                        assertEquals(0.0, expected[x][z], 1e-15, "round " + round + ": " + t + " is not derived");
                        continue;
                    }
                    assertTrue(e.closureReliability(t).isPresent(), "round " + round + ": " + t
                            + " by the two-terminal reliability, not the path lineage");
                    assertEquals(expected[x][z], e.probability(t), 1e-12, "round " + round + ": " + t);
                    Estimate est = e.estimate(t);
                    assertTrue(est.isExact());
                    assertEquals(expected[x][z], est.lower(), 1e-12, "round " + round + ": " + t);
                    pairs++;
                    selfPairs += x == z ? 1 : 0;
                }
            }
        }
        assertTrue(pairs > 300 && selfPairs > 20, pairs + " pairs, " + selfPairs + " pairs (x, x)");
    }
}
