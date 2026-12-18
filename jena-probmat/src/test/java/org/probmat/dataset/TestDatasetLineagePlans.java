package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Dnf;
import org.probmat.prob.ReadOnce;

/**
 * For every fact with plan=lineage whose lineage needs no closure pair, the recorded lineage equals the
 * minimal DNF of truth.json once the certain facts are set to true, the read-once verdict agrees, and the probability
 * matches. Facts that depend on closure pairs belong to {@link TestDatasetClosure}.
 */
public class TestDatasetLineagePlans {
    static final double EPS = 1e-9;

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    static Set<Set<Triple>> clauses(Dnf d) {
        Set<Set<Triple>> out = new HashSet<>();
        for (BitSet b : d.terms()) {
            Set<Triple> c = new HashSet<>();
            b.stream().forEach(i -> c.add(d.variables().get(i)));
            out.add(c);
        }
        return out;
    }

    static Set<Set<Triple>> clauses(List<Set<String>> ids, Truth truth) {
        Set<Set<Triple>> out = new HashSet<>();
        for (Set<String> c : ids) {
            Set<Triple> s = new HashSet<>();
            c.forEach(id -> s.add(truth.aboxIds().get(id)));
            out.add(s);
        }
        return out;
    }

    /** The read-once verdict of a DNF after setting its certain variables to true, as truth.json decides it. */
    static boolean readOnceWithoutCertain(Dnf d, AnnotatedGraph abox) {
        List<BitSet> terms = new ArrayList<>();
        for (BitSet t : d.terms()) {
            BitSet c = (BitSet) t.clone();
            for (int i = t.nextSetBit(0); i >= 0; i = t.nextSetBit(i + 1)) {
                if (abox.isCertain(d.variables().get(i))) {
                    c.clear(i);
                }
            }
            terms.add(c);
        }
        Dnf r = Dnf.of(d.variables(), terms);
        if (r.terms().stream().anyMatch(BitSet::isEmpty)) {
            return true;
        }
        return ReadOnce.test(r, 1 << 16).verdict() == ReadOnce.Verdict.READ_ONCE;
    }

    record Outcome(int checked, int needsClosure) {}

    static Outcome check(Instance inst) {
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())), abox,
                SmallDataset.rules(inst.family()));
        Truth truth = inst.truth();
        int checked = 0;
        int needsClosure = 0;
        for (Fact f : truth.facts().values()) {
            if (!f.plan().equals("lineage")) {
                continue;
            }
            Dnf d;
            try {
                d = e.lineageDnf(f.triple());
            } catch (UnsupportedOperationException ex) {
                needsClosure++;
                continue;
            }
            assertEquals(clauses(f.lineageUncertain(), truth), clauses(SmallDataset.withoutCertain(d, abox)),
                    inst + ": lineage of " + f.triple());
            assertEquals(f.readOnce(), readOnceWithoutCertain(d, abox), inst + ": read-once verdict of " + f.triple());
            assertEquals(f.pr(), e.probability(d), EPS, inst + ": " + f.triple());
            checked++;
        }
        return new Outcome(checked, needsClosure);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void lineageFactsMatchTruth(Instance inst) {
        Outcome o = check(inst);
        if (inst.family().equals("nesting") || inst.family().equals("recursion")) {
            assertEquals(0, o.needsClosure(), inst + ": every lineage fact of this family is complete");
        }
    }

    @Test
    public void coverage() {
        int checked = 0;
        int deferred = 0;
        int nonReadOnce = 0;
        for (Instance inst : SmallDataset.instances()) {
            Outcome o = check(inst);
            checked += o.checked();
            deferred += o.needsClosure();
            for (Fact f : inst.truth().facts().values()) {
                if (f.plan().equals("lineage") && !f.readOnce()) {
                    nonReadOnce++;
                }
            }
        }
        assertEquals(181, checked + deferred, "the dataset has 181 lineage facts, 107 of them memberships of the reach family");
        assertTrue(checked >= 50, checked + " lineage facts checked, " + deferred + " left to the closure module");
        assertTrue(nonReadOnce > 0);
    }

    @Test
    public void dagAndFixpointAgree() {
        Set<String> cycles = Set.of("dependency-cycle", "contact-cycle");
        int checkedOnCycles = 0;
        for (Instance inst : SmallDataset.instances()) {
            AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
            ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())), abox,
                    SmallDataset.rules(inst.family()));
            Map<Triple, Set<Set<Triple>>> fromFixpoint = e.fixpointClauses();
            boolean cycle = inst.family().equals("recursion") && cycles.contains(inst.name());
            for (Map.Entry<Triple, Set<Set<Triple>>> en : fromFixpoint.entrySet()) {
                int node = e.lineage().root(en.getKey());
                if (cycle) {
                    assertTrue(node >= 0 && e.lineage().references(node).isEmpty(),
                            inst + ": the DAG unrolls the cycle below " + en.getKey());
                }
                if (node >= 0 && e.lineage().references(node).isEmpty()) {
                    assertEquals(en.getValue(), clauses(Dnf.of(e.lineage(), node, 1 << 16)), inst + ": " + en.getKey());
                    if (cycle) {
                        checkedOnCycles++;
                    }
                }
            }
        }
        assertTrue(checkedOnCycles > 0, "the cyclic recursion instances are compared");
    }
}
