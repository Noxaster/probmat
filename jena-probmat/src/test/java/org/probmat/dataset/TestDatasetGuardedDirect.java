package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.function.Supplier;
import java.util.stream.Stream;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Fact;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;
import org.probmat.plan.PlanSet.Kind;
import org.probmat.plan.PlanSet.Relation;

/**
 * The switches of the safe and guarded plans change no value. With the lifted plans evaluated in Java
 * (-Dprobmat.planEval=direct), the guards checked on in-memory indexes (-Dprobmat.guardEval=index) and the lineage of
 * guarded facts taken from the rewriting (-Dprobmat.guardedLineage=rewriting), every instance has the same violators,
 * plan values, probabilities, lineages and conditional probabilities as with SPARQL and the recorder, and they match
 * truth.json, for facts that pass their guard and for facts that fail it.
 */
public class TestDatasetGuardedDirect {
    static final double EPS = 1e-9;

    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    static Map<String, String> allOn() {
        Map<String, String> m = new LinkedHashMap<>();
        m.put("probmat.planEval", "direct");
        m.put("probmat.guardEval", "index");
        m.put("probmat.guardedLineage", "rewriting");
        return m;
    }

    /** The reference: plans in SPARQL, guards in SPARQL, the lineage of guarded facts from the recorder. */
    static Map<String, String> allOff() {
        Map<String, String> m = new LinkedHashMap<>();
        m.put("probmat.planEval", "sparql");
        m.put("probmat.guardEval", "sparql");
        m.put("probmat.guardedLineage", "recorded");
        return m;
    }

    static ProbMatEngine reference(Instance inst) {
        return with(allOff(), () -> engine(inst));
    }

    static <T> T with(Map<String, String> props, Supplier<T> body) {
        Map<String, String> old = new HashMap<>();
        props.keySet().forEach(k -> old.put(k, System.getProperty(k)));
        try {
            props.forEach(System::setProperty);
            return body.get();
        } finally {
            old.forEach((k, v) -> {
                if (v == null) {
                    System.clearProperty(k);
                } else {
                    System.setProperty(k, v);
                }
            });
        }
    }

    static ProbMatEngine engine(Instance inst) {
        return new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
    }

    static ProbMatEngine engine(Instance inst, String key, String value) {
        return with(Map.of(key, value), () -> engine(inst));
    }

    static PlanSet plans(Instance inst) {
        return PlanSet.read(TestDatasetSafePlans.plans(inst.family()));
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void indexGuardsFindTheSparqlViolators(Instance inst) {
        ProbMatEngine sparql = engine(inst, "probmat.guardEval", "sparql");
        ProbMatEngine index = engine(inst, "probmat.guardEval", "index");
        assertEquals(sparql.guardViolators(), index.guardViolators(), inst.toString());
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void liftedPlansGiveTheSparqlValues(Instance inst) {
        compareLifted(inst);
    }

    @Test
    public void liftedPlansCoverSafeAndGuardedFacts() {
        int[] n = new int[2];
        for (Instance inst : SmallDataset.instances()) {
            int[] c = compareLifted(inst);
            n[0] += c[0];
            n[1] += c[1];
        }
        assertTrue(n[0] > 100 && n[1] > 20, n[0] + " safe and " + n[1] + " guarded facts compared");
    }

    /** The numbers of safe and of guarded facts of the materialization compared with the SPARQL plans. */
    static int[] compareLifted(Instance inst) {
        ProbMatEngine sparql = reference(inst);
        ProbMatEngine direct = engine(inst, "probmat.planEval", "direct");
        int[] n = new int[2];
        for (Relation r : plans(inst).relations().values()) {
            if (r.kind() != Kind.SAFE && r.kind() != Kind.GUARDED) {
                continue;
            }
            ExtendedIterator<Triple> it = r.arity() == 1
                    ? direct.graph().find(Node.ANY, RDF.type.asNode(), r.node())
                    : direct.graph().find(Node.ANY, r.node(), Node.ANY);
            for (Triple f : it.toList()) {
                assertEquals(sparql.probability(f), direct.probability(f), 1e-12, inst + ": " + f);
                n[r.kind() == Kind.SAFE ? 0 : 1]++;
            }
        }
        for (Fact f : inst.truth().facts().values()) {
            if (f.plan().equals("safe") || f.plan().equals("guarded")) {
                assertEquals(f.pr(), direct.probability(f.triple()), EPS, inst + ": " + f.triple());
            }
        }
        assertEquals(0.0, direct.timings().get("safe_sparql_s"), 0.0, inst.toString());
        assertTrue(direct.sparqlPlanSeconds().isEmpty(), inst.toString());
        return n;
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void lineageFromTheRewritingIsTheRecordedLineage(Instance inst) {
        ProbMatEngine recorded = reference(inst);
        ProbMatEngine rewriting = engine(inst, "probmat.guardedLineage", "rewriting");
        for (Fact f : inst.truth().facts().values()) {
            if (!f.plan().equals("guarded")) {
                continue;
            }
            assertEquals(TestDatasetLineagePlans.clauses(f.lineage(), inst.truth()),
                    TestDatasetLineagePlans.clauses(rewriting.lineageDnf(f.triple())), inst + ": lineage of " + f.triple());
            assertEquals(TestDatasetLineagePlans.clauses(recorded.lineageDnf(f.triple())),
                    TestDatasetLineagePlans.clauses(rewriting.lineageDnf(f.triple())), inst + ": lineage of " + f.triple());
            assertEquals(f.pr(), rewriting.probability(f.triple()), EPS, inst + ": " + f.triple());
        }
        assertTrue(rewriting.recordedCounts()[0] <= recorded.recordedCounts()[0], inst.toString());
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void allSwitchesTogetherMatchTruth(Instance inst) {
        ProbMatEngine e = with(allOn(), () -> engine(inst));
        assertEquals(inst.truth().prCons(), e.consistency(), EPS, inst + ": Pr(cons)");
        for (Fact f : inst.truth().facts().values()) {
            if (f.plan().equals("guarded")) {
                assertEquals(f.guardHolds(), e.guardHolds(f.triple()), inst + ": guard of " + f.triple());
            }
            assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": " + f.triple());
            OptionalDouble c = e.conditionalProbability(f.triple());
            if (f.prCond() == null) {
                assertTrue(c.isEmpty(), inst + ": Pr(" + f.triple() + " | cons) is undefined");
            } else {
                assertEquals(f.prCond(), c.getAsDouble(), EPS, inst + ": Pr(" + f.triple() + " | cons)");
            }
        }
    }

    @Test
    public void bothBranchesOfTheGuardAndFewerFirings() {
        int holds = 0;
        int fails = 0;
        long before = 0;
        long after = 0;
        for (Instance inst : SmallDataset.instances("guarded", "mixed").toList()) {
            ProbMatEngine e = with(allOn(), () -> engine(inst));
            for (Fact f : inst.truth().facts().values()) {
                if (!f.plan().equals("guarded")) {
                    continue;
                }
                if (e.guardHolds(f.triple())) {
                    holds++;
                } else {
                    fails++;
                }
                assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": " + f.triple());
            }
            before += reference(inst).recordedCounts()[0];
            after += e.recordedCounts()[0];
        }
        assertTrue(holds > 0 && fails > 0, holds + " facts pass their guard, " + fails + " fail it");
        assertTrue(after < before, "recorded firings: " + before + " with the recorder, " + after + " with the rewriting");
    }
}
