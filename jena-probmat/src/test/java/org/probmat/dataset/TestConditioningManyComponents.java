package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/**
 * Conditioning beyond the range of a double. An instance of the small dataset is copied hundreds of times with its
 * individuals renamed, so the copies share no triple: the components of bottom are those of the instance, once per
 * copy, and Pr(cons) is the instance's Pr(cons) to the power of the copies, far below the smallest double. The
 * probability of every fact of every copy, unconditioned and given consistency, is that of the instance, which
 * truth.json gives by enumerating its worlds.
 */
public class TestConditioningManyComponents {
    static final double EPS = 1e-9;

    @TempDir
    static Path tmp;

    record Case(String family, String instance, int copies) {
        Instance inst() {
            return new Instance(family, instance);
        }

        @Override
        public String toString() {
            return family + "/" + instance + " x" + copies;
        }
    }

    static Stream<Case> cases() {
        return Stream.of(new Case("conditioning", "prop-star-representative", 300),
                new Case("conditioning", "random-1", 150),
                new Case("conditioning", "safe-groups", 400));
    }

    /** The individual of copy k. */
    static Node rename(Node n, int k) {
        return NodeFactory.createURI(n.getURI() + "_c" + k);
    }

    static Triple rename(Triple t, int k) {
        Node o = RDF.type.asNode().equals(t.getPredicate()) ? t.getObject() : rename(t.getObject(), k);
        return Triple.create(rename(t.getSubject(), k), t.getPredicate(), o);
    }

    /** Turtle of the copies of the instance's ABox, every triple annotated with its probability. */
    static Path copies(Truth truth, int copies, String name) throws IOException {
        return copies(truth, 0, copies, name);
    }

    /** As {@link #copies(Truth, int, String)}, for the copies from, ..., to - 1. */
    static Path copies(Truth truth, int from, int to, String name) throws IOException {
        StringBuilder sb = new StringBuilder();
        for (int k = from; k < to; k++) {
            for (Map.Entry<Triple, Double> a : truth.aboxProb().entrySet()) {
                Triple t = rename(a.getKey(), k);
                String spo = "<" + t.getSubject().getURI() + "> <" + t.getPredicate().getURI() + "> <"
                        + t.getObject().getURI() + ">";
                sb.append(spo).append(" .\n");
                sb.append("<< ").append(spo).append(" >> <").append(AnnotatedGraph.PROB.getURI()).append("> ")
                        .append(Double.toString(a.getValue())).append(" .\n");
            }
        }
        Path p = tmp.resolve(name + ".ttl");
        Files.writeString(p, sb.toString());
        return p;
    }

    static ProbMatEngine engine(String family, Path abox) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(family)), AnnotatedGraph.read(abox.toString()),
                SmallDataset.rules(family));
    }

    /** The components of the minimal clauses of bottom over the uncertain facts of truth.json. */
    static int components(Truth truth) {
        List<Set<String>> minimal = new ArrayList<>();
        for (Set<String> c : truth.botLineageUncertain()) {
            if (truth.botLineageUncertain().stream().noneMatch(d -> !d.equals(c) && c.containsAll(d))
                    && !minimal.contains(c)) {
                minimal.add(c);
            }
        }
        Map<String, String> parent = new HashMap<>();
        for (Set<String> c : minimal) {
            String first = c.iterator().next();
            for (String v : c) {
                parent.putIfAbsent(v, v);
                parent.put(root(parent, v), root(parent, first));
            }
        }
        return (int) parent.keySet().stream().filter(v -> root(parent, v).equals(v)).count();
    }

    private static String root(Map<String, String> parent, String v) {
        parent.putIfAbsent(v, v);
        while (!parent.get(v).equals(v)) {
            v = parent.get(v);
        }
        return v;
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("cases")
    public void everyCopyKeepsTheConditionalProbabilityOfTheInstance(Case c) throws IOException {
        Truth truth = c.inst().truth();
        ProbMatEngine e = engine(c.family(), copies(truth, c.copies(), c.instance()));
        double log10 = c.copies() * Math.log10(truth.prCons());
        assertTrue(log10 < -300, c + ": Pr(cons) must be below 1e-300, is 1e" + log10);
        assertTrue(e.consistent(), c + ": Pr(cons) > 0");
        assertEquals(0.0, e.consistency(), 0.0, c + ": Pr(cons) underflows as a double");
        assertEquals(log10, e.log10Consistency(), 1e-9, c + ": log10 Pr(cons)");
        assertEquals(c.copies() * components(truth), e.conflicts().size(), c + ": components of bottom");
        int changed = 0;
        for (int k = 0; k < c.copies(); k++) {
            for (Fact f : truth.facts().values()) {
                if (f.triple().equals(SmallDataset.BOTTOM)) {
                    continue;
                }
                Triple t = rename(f.triple(), k);
                String what = c + ": copy " + k + ", " + f.triple();
                assertEquals(f.pr(), e.probability(t), EPS, what + ", Pr");
                assertEquals(f.prCond(), e.conditionalProbability(t).getAsDouble(), EPS, what + ", Pr given cons");
                if (Math.abs(f.prCond() - f.pr()) > EPS) {
                    changed++;
                }
            }
        }
        assertTrue(changed >= c.copies(), c + ": conditioning changes some fact of every copy");
    }

    /** One copy whose certain facts contradict each other makes Pr(cons) = 0, however many other copies there are. */
    @Test
    public void aCertainConflictLeavesConditioningUndefined() throws IOException {
        Truth many = new Instance("conditioning", "prop-star-representative").truth();
        Truth zero = new Instance("conditioning", "pr-cons-zero").truth();
        StringBuilder ttl = new StringBuilder(Files.readString(copies(many, 200, "many")));
        ttl.append(Files.readString(copies(zero, 200, 201, "zero")));
        Path abox = tmp.resolve("many-and-zero.ttl");
        Files.writeString(abox, ttl.toString());
        ProbMatEngine e = engine("conditioning", abox);
        assertTrue(!e.consistent());
        assertEquals(0.0, e.consistency(), 0.0);
        assertEquals(Double.NEGATIVE_INFINITY, e.log10Consistency(), 0.0);
        for (int k = 0; k < 200; k += 50) {
            for (Fact f : many.facts().values()) {
                assertTrue(e.conditionalProbability(rename(f.triple(), k)).isEmpty(), f.triple().toString());
            }
        }
    }
}
