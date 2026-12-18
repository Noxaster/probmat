package org.probmat.controls;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.BitSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Dnf;

/**
 * Noisy-or on the small dataset: noisy-or over the minimal proofs against the lineages of
 * truth.json, and stepwise propagation against values computed by hand.
 */
public class TestNoisyOr {
    static final double EPS = 1e-9;

    @Test
    public void rareProofsSurviveNoisyOr() {
        Triple a = binary("p", "a", "b");
        Triple b = binary("p", "b", "c");
        Dnf single = Dnf.of(List.of(a), List.of(BitSet.valueOf(new long[] {1})));
        assertEquals(1e-20, NoisyOr.overProofs(single, t -> 1e-20), 1e-34);
        Dnf either = Dnf.of(List.of(a, b), List.of(BitSet.valueOf(new long[] {1}), BitSet.valueOf(new long[] {2})));
        assertEquals(2e-20, NoisyOr.overProofs(either, t -> 1e-20), 1e-34);
        assertEquals(0, NoisyOr.overProofs(either, t -> 0));
        assertEquals(1, NoisyOr.overProofs(either, t -> 1));
    }

    @Test
    public void rareAssertedFactPropagatesThroughRules() {
        Triple base = binary("p", "a", "b");
        Triple middle = binary("q", "a", "b");
        Triple result = binary("r", "a", "b");
        NoisyOr.Derivations d = new NoisyOr.Derivations();
        int r = d.id(result);
        int m = d.id(middle);
        int b = d.id(base);
        d.add(r, new int[] {m});
        d.add(m, new int[] {b});
        NoisyOr.Stepwise s = NoisyOr.stepwise(d, t -> t.equals(base) ? 1e-20 : 0, 1e-30, 10);
        assertTrue(s.converged());
        for (Triple t : List.of(base, middle, result)) {
            assertEquals(1e-20, s.values().get(t), 1e-34);
        }
    }

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    static PlanSet plans(Instance inst) {
        return PlanSet.read(SmallDataset.root().getParent().resolve("probmat-small-plans").resolve(inst.family()))
                .recordingAll();
    }

    static ProbMatEngine engine(Instance inst, PlanSet plans) {
        return new ProbMatEngine(plans, AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    static Triple unary(String cls, String x) {
        return Triple.create(NodeFactory.createURI(SmallDataset.EX + x), RDF.type.asNode(),
                NodeFactory.createURI(SmallDataset.EX + cls));
    }

    static Triple binary(String p, String x, String y) {
        return Triple.create(NodeFactory.createURI(SmallDataset.EX + x), NodeFactory.createURI(SmallDataset.EX + p),
                NodeFactory.createURI(SmallDataset.EX + y));
    }

    /** Noisy-or over the clauses of a lineage of truth.json, from the probabilities of the asserted facts. */
    static double noisyOr(List<Set<String>> lineage, Truth truth) {
        double none = 1.0;
        for (Set<String> c : lineage) {
            double proof = 1.0;
            for (String id : c) {
                proof *= truth.aboxProb().get(truth.aboxIds().get(id));
            }
            none *= 1.0 - proof;
        }
        return 1.0 - none;
    }

    static Map<Triple, Double> stepwise(Instance inst) {
        PlanSet plans = plans(inst);
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        ProbMatEngine e = new ProbMatEngine(plans, abox, SmallDataset.rules(inst.family()));
        NoisyOr.Stepwise s = NoisyOr.stepwise(NoisyOr.derivations(e, plans, 1_000_000),
                t -> abox.isAsserted(t) ? abox.probability(t) : 0.0, 1e-12, 100_000);
        assertTrue(s.converged(), inst + ": stepwise propagation converges");
        return s.values();
    }

    /**
     * With every relation recorded, the lineage of every fact has the probability of truth.json, and noisy-or over
     * its terms is noisy-or over the clauses of truth.json. Both lineages are taken with the certain facts set to
     * true: proofs that differ only in certain facts count once.
     */
    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void overProofsMatchesTheLineagesOfTheTruth(Instance inst) {
        PlanSet plans = plans(inst);
        ProbMatEngine e = engine(inst, plans);
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        Truth truth = inst.truth();
        for (Fact f : truth.facts().values()) {
            assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": Pr(" + f.triple() + ")");
            assertEquals(f.pr(), e.probability(e.lineageDnf(f.triple())), EPS, inst + ": Pr of the lineage of "
                    + f.triple());
            assertEquals(noisyOr(f.lineageUncertain(), truth),
                    NoisyOr.overProofs(SmallDataset.withoutCertain(e.lineageDnf(f.triple()), abox), abox::probability),
                    EPS, inst + ": noisy-or over the proofs of " + f.triple());
        }
    }

    @Test
    public void runningExampleGivesTheValueOfThePaper() {
        Instance inst = new Instance("running", "paper");
        PlanSet plans = plans(inst);
        ProbMatEngine e = engine(inst, plans);
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        Triple employed = unary("Employed", "alice");
        assertEquals(0.846, e.probability(employed), EPS);
        assertEquals(0.8964, NoisyOr.overProofs(e.lineageDnf(employed), abox::probability), EPS);
        Map<Triple, Double> s = stepwise(inst);
        assertEquals(0.72, s.get(binary("worksIn", "alice", "dublin")), EPS);
        assertEquals(0.63, s.get(binary("worksIn", "alice", "ireland")), EPS);
        assertEquals(0.8964, s.get(employed), EPS);
        assertEquals(0.9, s.get(binary("worksAt", "alice", "uni")), EPS);
    }

    /**
     * Head(bob) has two proofs that share hasSubunit(lab, dept): Pr = 0.4 * (1 - 0.4 * 0.5) = 0.32, and both readings
     * of noisy-or give 1 - (1 - 0.6 * 0.4) * (1 - 0.5 * 0.4) = 0.392. Along the closure of partOf, stepwise
     * propagation multiplies the edges of the one path.
     */
    @Test
    public void sharedProofsInflateTheEndToEndExample() {
        Instance inst = new Instance("mixed", "end-to-end");
        PlanSet plans = plans(inst);
        ProbMatEngine e = engine(inst, plans);
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        Triple head = unary("Head", "bob");
        assertEquals(0.32, e.probability(head), EPS);
        assertEquals(0.392, NoisyOr.overProofs(e.lineageDnf(head), abox::probability), EPS);
        Map<Triple, Double> s = stepwise(inst);
        assertEquals(0.392, s.get(head), EPS);
        assertEquals(0.4, s.get(unary("Unit", "lab")), EPS);
        assertEquals(0.56, s.get(binary("partOf", "lab", "country")), EPS);
        assertEquals(0.28, s.get(unary("InRegion", "lab")), EPS);
        assertEquals(0.42, s.get(binary("partOf", "dept", "country")), EPS);
    }

    /**
     * advises(t1, s1) is asserted with 0.5 and also derived from advisedBy(s1, t1), which is derived from it: on this
     * cycle stepwise propagation reaches the fixpoint v = 1 - 0.5 * (1 - v), that is 1, while noisy-or over the
     * minimal proofs keeps the one proof.
     */
    @Test
    public void stepwiseGoesToOneOnACycleOfInverseProperties() {
        Instance inst = new Instance("safe", "self-loop");
        PlanSet plans = plans(inst);
        ProbMatEngine e = engine(inst, plans);
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        Triple advises = binary("advises", "t1", "s1");
        assertEquals(0.5, e.probability(advises), EPS);
        assertEquals(0.5, NoisyOr.overProofs(e.lineageDnf(advises), abox::probability), EPS);
        Map<Triple, Double> s = stepwise(inst);
        assertEquals(1.0, s.get(advises), EPS);
        assertEquals(1.0, s.get(binary("advisedBy", "s1", "t1")), EPS);
        assertEquals(1.0, s.get(binary("knows", "s1", "t1")), EPS);
    }

    @Test
    public void derivationsCountBodiesOnceAndSkipTheirOwnHead() {
        NoisyOr.Derivations d = new NoisyOr.Derivations();
        int a = d.id(binary("p", "a", "b"));
        int b = d.id(binary("p", "b", "a"));
        int c = d.id(binary("q", "a", "b"));
        d.add(a, new int[] {b});
        d.add(a, new int[] {b, b});
        d.add(a, new int[] {a, c});
        d.add(a, new int[] {c, b});
        d.add(a, new int[] {b, c});
        assertEquals(2, d.derivationsOf(binary("p", "a", "b")));
        assertEquals(-1, d.derivationsOf(binary("r", "a", "b")));
    }
}
