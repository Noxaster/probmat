package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.OptionalDouble;
import java.util.stream.Stream;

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

/**
 * Every closure pair, (x, x) included, has the lineage and the probability of truth.json; where the
 * edges are independent, the two-terminal reliability equals the probability of the path lineage; and the lineage
 * facts that depend on closure pairs, such as InRegion, are complete and correct.
 */
public class TestDatasetClosure {
    static final double EPS = 1e-9;

    static Stream<Instance> closureInstances() {
        return SmallDataset.instances("closure", "mixed");
    }

    record Counts(int closure, int twoTerminal, int selfPairs, int dependent) {}

    static Counts check(Instance inst) {
        AnnotatedGraph abox = AnnotatedGraph.read(inst.abox().toString());
        ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())), abox,
                SmallDataset.rules(inst.family()));
        Truth truth = inst.truth();
        int closure = 0;
        int twoTerminal = 0;
        int selfPairs = 0;
        int dependent = 0;
        for (Fact f : truth.facts().values()) {
            if (f.plan().equals("closure")) {
                Dnf d = e.lineageDnf(f.triple());
                assertEquals(TestDatasetLineagePlans.clauses(f.lineageUncertain(), truth),
                        TestDatasetLineagePlans.clauses(SmallDataset.withoutCertain(d, abox)),
                        inst + ": lineage of " + f.triple());
                double exact = e.probability(d);
                assertEquals(f.pr(), exact, EPS, inst + ": path lineage of " + f.triple());
                OptionalDouble rel = e.closureReliability(f.triple());
                if (rel.isPresent()) {
                    assertEquals(exact, rel.getAsDouble(), EPS, inst + ": two-terminal reliability of " + f.triple());
                    twoTerminal++;
                }
                assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": " + f.triple());
                closure++;
                if (f.triple().getSubject().equals(f.triple().getObject())) {
                    selfPairs++;
                }
            } else if (f.plan().equals("lineage")) {
                Dnf d = e.lineageDnf(f.triple());
                assertEquals(TestDatasetLineagePlans.clauses(f.lineageUncertain(), truth),
                        TestDatasetLineagePlans.clauses(SmallDataset.withoutCertain(d, abox)),
                        inst + ": lineage of " + f.triple());
                assertEquals(f.pr(), e.probability(f.triple()), EPS, inst + ": " + f.triple());
                dependent++;
            }
        }
        return new Counts(closure, twoTerminal, selfPairs, dependent);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("closureInstances")
    public void closureFactsMatchTruth(Instance inst) {
        check(inst);
    }

    @Test
    public void coverage() {
        int closure = 0;
        int twoTerminal = 0;
        int selfPairs = 0;
        int dependent = 0;
        for (Instance inst : closureInstances().toList()) {
            Counts c = check(inst);
            closure += c.closure();
            twoTerminal += c.twoTerminal();
            selfPairs += c.selfPairs();
            dependent += c.dependent();
        }
        System.out.println("closure facts: " + closure + ", by two-terminal reliability: " + twoTerminal
                + ", pairs (x, x): " + selfPairs + ", dependent lineage facts: " + dependent);
        assertEquals(178, closure, "the dataset has 178 closure facts");
        assertTrue(twoTerminal > 0 && selfPairs > 0, twoTerminal + " by two-terminal reliability, " + selfPairs + " pairs (x, x)");
        assertEquals(18, dependent, "15 InRegion and 3 PubliclyFunded lineage facts in these families");
    }
}
