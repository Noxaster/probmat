package org.probmat.controls;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.condition.EnabledIfSystemProperty;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.controls.CombinationRun.Combination;
import org.probmat.controls.CombinationRun.Scores;
import org.probmat.controls.CombinationRun.Settings;
import org.probmat.dataset.SmallDataset;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.plan.PlanSet;

/**
 * {@link CombinationRun} on every instance of the small dataset: its materializations against the engine and stock
 * RETE, its noisy-or against {@link NoisyOr#stepwise} over {@link NoisyOr#derivations}, and its max against a naive
 * iteration over the same derivations. The derivations of {@link NoisyOr} come from the log of an engine that records
 * every relation; where the closure filter of the engine left out firings, that log is incomplete and the comparison
 * is skipped, and the test that runs with -Dprobmat.closureFilter=false covers every instance.
 */
public class TestCombinationSmallDataset {
    static final double NOISY_OR_TOLERANCE = 1e-9;
    /** The products of a derivation multiply in another order in the two programs. */
    static final double MAX_TOLERANCE = 1e-12;

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    record Case(Instance inst, PlanSet plans, AnnotatedGraph abox, List<Rule> rules, Node bottom) {
        static Case of(Instance inst) {
            PlanSet plans = PlanSet.read(SmallDataset.root().getParent().resolve("probmat-small-plans")
                    .resolve(inst.family())).recordingAll();
            return new Case(inst, plans, AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()),
                    ProbMatEngine.bottomNode(plans));
        }

        ProbMatEngine engine() {
            return new ProbMatEngine(plans, abox, rules);
        }

        double base(Triple t) {
            return abox.isAsserted(t) ? abox.probability(t) : 0.0;
        }
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void materializationsMatchTheEngineAndStockRete(Instance inst) {
        Case c = Case.of(inst);
        Set<Triple> engine = new HashSet<>();
        for (Triple t : c.engine().materialization()) {
            if (!t.getPredicate().equals(c.bottom())) {
                engine.add(t);
            }
        }
        Set<Triple> plain = CombinationRun.facts(CombinationRun.materializer(c.rules(), c.abox().asserted(), null)
                .materialization(), c.bottom());
        Set<Triple> recorded = CombinationRun.facts(CombinationRun.materializer(c.rules(), c.abox().asserted(),
                new LineageRecorder(LineageScope.all())).materialization(), c.bottom());
        Set<Triple> stock = CombinationRun.facts(CombinationRun.stock(c.rules(), c.abox().asserted()), c.bottom());
        assertEquals(engine, plain, inst + ": plain");
        assertEquals(engine, recorded, inst + ": record");
        assertEquals(engine, stock, inst + ": stock");
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void scoresMatchPropagationOverTheDerivationsOfNoisyOr(Instance inst) {
        Case c = Case.of(inst);
        ProbMatEngine e = c.engine();
        assumeTrue(e.skippedByClosure() == 0, inst + ": the closure filter left out " + e.skippedByClosure()
                + " firings");
        compare(c, e);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    @EnabledIfSystemProperty(named = "probmat.closureFilter", matches = "false")
    public void withoutTheClosureFilterEveryInstanceMatches(Instance inst) {
        Case c = Case.of(inst);
        ProbMatEngine e = c.engine();
        assertEquals(0, e.skippedByClosure());
        compare(c, e);
    }

    static void compare(Case c, ProbMatEngine e) {
        NoisyOr.Derivations d = NoisyOr.derivations(e, c.plans(), 10_000_000);
        NoisyOr.Stepwise stepwise = NoisyOr.stepwise(d, c::base, 1e-12, 100_000);
        assertTrue(stepwise.converged(), c.inst() + ": stepwise converges");
        Map<Triple, Double> naiveMax = naiveMax(d, c);
        for (Combination rule : Combination.values()) {
            Scores s = CombinationRun.scores(c.rules(), c.abox(), c.bottom(), rule, Settings.defaults());
            assertTrue(s.propagation().converged(), c.inst() + " " + rule.mode() + " converges");
            Map<Triple, Double> expected = rule == Combination.MAX ? naiveMax : stepwise.values();
            double tolerance = rule == Combination.MAX ? MAX_TOLERANCE : NOISY_OR_TOLERANCE;
            Map<Triple, Double> actual = s.asMap();
            assertEquals(expected.keySet(), actual.keySet(), c.inst() + ": the facts");
            expected.forEach((t, v) -> assertEquals(v, actual.get(t), tolerance, c.inst() + " " + rule.mode() + " " + t));
        }
    }

    /**
     * max by Gauss-Seidel rounds from 0 over the derivations of {@link NoisyOr}: v(f) = max(base(f), max over the
     * derivations of the product of their body values), until no value increases. The values are products of
     * probabilities along derivation trees, and a cycle cannot increase a product, so this ends within n + 1 rounds.
     */
    static Map<Triple, Double> naiveMax(NoisyOr.Derivations d, Case c) {
        int n = d.size();
        double[] v = new double[n];
        boolean changed = true;
        int rounds = 0;
        while (changed) {
            assertTrue(rounds++ <= n + 1, c.inst() + ": max ends within n + 1 rounds");
            changed = false;
            for (int i = 0; i < n; i++) {
                double nv = c.base(d.facts.get(i));
                for (int[] body : d.of.get(i)) {
                    double product = 1.0;
                    for (int b : body) {
                        product *= v[b];
                    }
                    nv = Math.max(nv, product);
                }
                if (nv > v[i]) {
                    v[i] = nv;
                    changed = true;
                }
            }
        }
        Map<Triple, Double> out = new HashMap<>();
        for (int i = 0; i < n; i++) {
            out.put(d.facts.get(i), v[i]);
        }
        return out;
    }
}
