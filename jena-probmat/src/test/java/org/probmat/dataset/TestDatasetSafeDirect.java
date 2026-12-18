package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Supplier;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.plan.PlanSet.Kind;

/**
 * Safe relations with a single-atom rewriting give the same probabilities through their SPARQL plan and through the
 * direct evaluation on the annotations (-Dprobmat.safeDirect=true), and both match truth.json. The engine times each
 * SPARQL plan, and only those.
 */
public class TestDatasetSafeDirect {

    static Stream<SmallDataset.Instance> all() {
        return SmallDataset.instances().stream();
    }

    static <T> T withSafeDirect(boolean on, Supplier<T> body) {
        String old = System.getProperty("probmat.safeDirect");
        try {
            if (on) {
                System.setProperty("probmat.safeDirect", "true");
            } else {
                System.clearProperty("probmat.safeDirect");
            }
            return body.get();
        } finally {
            if (old == null) {
                System.clearProperty("probmat.safeDirect");
            } else {
                System.setProperty("probmat.safeDirect", old);
            }
        }
    }

    /** An engine whose other plans run in SPARQL, the evaluation that the direct safe plans replace. */
    static ProbMatEngine engine(SmallDataset.Instance inst) {
        return TestDatasetGuardedDirect.with(Map.of("probmat.planEval", "sparql"),
                () -> new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                        AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family())));
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void bothWaysAgree(SmallDataset.Instance inst) {
        ProbMatEngine sparql = withSafeDirect(false, () -> engine(inst));
        ProbMatEngine direct = withSafeDirect(true, () -> engine(inst));
        for (Map.Entry<org.apache.jena.graph.Triple, SmallDataset.Fact> e : inst.truth().facts().entrySet()) {
            if (!e.getValue().plan().equals("safe")) {
                continue;
            }
            double a = sparql.probability(e.getKey());
            double b = direct.probability(e.getKey());
            assertEquals(a, b, 1e-12, inst + " " + e.getKey());
            assertEquals(e.getValue().pr(), b, 1e-9, inst + " " + e.getKey());
        }
    }

    @Test
    public void theDirectEvaluationIsUsed() {
        double relations = 0;
        for (SmallDataset.Instance inst : SmallDataset.instances()) {
            relations += withSafeDirect(true, () -> engine(inst)).timings().get("safe_relations_direct");
        }
        assertTrue(relations > 100, "relations evaluated directly: " + relations);
    }

    @Test
    public void eachSparqlPlanIsTimedAndNoDirectOne() {
        Set<String> families = new HashSet<>();
        for (SmallDataset.Instance inst : SmallDataset.instances()) {
            if (!families.add(inst.family())) {
                continue;
            }
            Set<String> sparql = new TreeSet<>();
            Set<String> sparqlWhenDirect = new TreeSet<>();
            int direct = 0;
            for (PlanSet.Relation r : PlanSet.read(TestDatasetSafePlans.plans(inst.family())).relations().values()) {
                if (r.kind() == Kind.SAFE && r.atoms() != null) {
                    sparql.add(r.name());
                    direct++;
                } else if (r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED) {
                    sparql.add(r.name());
                    sparqlWhenDirect.add(r.name());
                }
            }
            ProbMatEngine off = withSafeDirect(false, () -> engine(inst));
            ProbMatEngine on = withSafeDirect(true, () -> engine(inst));
            assertEquals(sparql, new TreeSet<>(off.sparqlPlanSeconds().keySet()), inst.toString());
            assertEquals(sparqlWhenDirect, new TreeSet<>(on.sparqlPlanSeconds().keySet()), inst.toString());
            assertEquals(direct, on.timings().get("safe_relations_direct"), 0.0, inst.toString());
            for (ProbMatEngine e : new ProbMatEngine[] {off, on}) {
                double sum = e.sparqlPlanSeconds().values().stream().mapToDouble(Double::doubleValue).sum();
                assertEquals(sum, e.timings().get("safe_sparql_s"), 1e-9, inst.toString());
            }
            assertEquals(0.0, off.timings().get("safe_direct_s"), 0.0, inst.toString());
        }
        assertTrue(families.size() >= 8, "families: " + families);
    }

    @Test
    public void eachPlanIsTimedWhicheverWayItRuns() {
        Set<String> families = new HashSet<>();
        for (SmallDataset.Instance inst : SmallDataset.instances()) {
            if (!families.add(inst.family())) {
                continue;
            }
            Set<String> withPlan = new TreeSet<>();
            for (PlanSet.Relation r : PlanSet.read(TestDatasetSafePlans.plans(inst.family())).relations().values()) {
                if (r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED) {
                    withPlan.add(r.name());
                }
            }
            for (boolean direct : new boolean[] {false, true}) {
                ProbMatEngine e = withSafeDirect(direct, () -> engine(inst));
                assertEquals(withPlan, new TreeSet<>(e.planSeconds().keySet()), inst + " direct " + direct);
                assertTrue(e.planSeconds().keySet().containsAll(e.sparqlPlanSeconds().keySet()), inst.toString());
                double sum = e.planSeconds().values().stream().mapToDouble(Double::doubleValue).sum();
                assertTrue(sum <= e.timings().get("safe_plans_s") + 1e-6, inst + ": " + sum);
            }
        }
        assertTrue(families.size() >= 8, "families: " + families);
    }
}
