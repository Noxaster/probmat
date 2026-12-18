package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertTrue;

import java.math.BigDecimal;
import java.math.MathContext;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.Dnf;
import org.probmat.prob.LogBounds;
import org.probmat.prob.SignedDnfBounds;

public class TestConditioningRounding {
    @Test
    public void signedBoundsContainExactPossibleWorldSums() {
        Random random = new Random(20261010);
        double[] choices = {0.0, 0.1, 0.3, 0.5, 0.999, 1.0};
        for (int trial = 0; trial < 160; trial++) {
            int n = 1 + random.nextInt(7);
            List<Triple> variables = new ArrayList<>();
            Map<Triple, Double> probabilities = new LinkedHashMap<>();
            for (int i = 0; i < n; i++) {
                Triple t = TestConditioningBounds.t("signed" + i);
                variables.add(t);
                probabilities.put(t, choices[random.nextInt(choices.length)]);
            }
            Dnf positive = Dnf.of(variables, randomTerms(random, n));
            Dnf forbidden = Dnf.of(variables, randomTerms(random, n));
            BigDecimal joint = BigDecimal.ZERO, cons = BigDecimal.ZERO;
            for (int mask = 0; mask < (1 << n); mask++) {
                BitSet world = BitSet.valueOf(new long[] {mask});
                BigDecimal weight = BigDecimal.ONE;
                for (int i = 0; i < n; i++) {
                    BigDecimal p = new BigDecimal(probabilities.get(variables.get(i)));
                    weight = weight.multiply(world.get(i) ? p : BigDecimal.ONE.subtract(p));
                }
                if (!holds(forbidden.terms(), world)) {
                    cons = cons.add(weight);
                    if (holds(positive.terms(), world)) joint = joint.add(weight);
                }
            }
            for (long budget : new long[] {0, 1, 10000}) {
                TestConsistencyBounds.assertContainsExactly(cons,
                        SignedDnfBounds.falseProbability(forbidden, probabilities::get, budget).probabilityBounds(),
                        "consistency trial=" + trial + ", budget=" + budget);
                TestConsistencyBounds.assertContainsExactly(joint,
                        SignedDnfBounds.joint(positive, forbidden, probabilities::get, budget).probabilityBounds(),
                        "joint trial=" + trial + ", budget=" + budget);
            }
        }
    }

    private static List<BitSet> randomTerms(Random random, int variables) {
        List<BitSet> terms = new ArrayList<>();
        for (int i = random.nextInt(8); i > 0; i--) {
            terms.add(BitSet.valueOf(new long[] {random.nextInt(1 << variables)}));
        }
        return terms;
    }

    private static boolean holds(List<BitSet> terms, BitSet world) {
        return terms.stream().anyMatch(term -> {
            BitSet missing = (BitSet) term.clone();
            missing.andNot(world);
            return missing.isEmpty();
        });
    }

    @Test
    public void longProductsEncloseExactBinaryInputs() {
        for (double probability : new double[] {0.1, 0.3, 0.9, 0.99, 0.999, 0.9999}) {
            for (int n : new int[] {5, 10, 25, 50, 100, 200, 500, 1000}) {
                Map<Triple, Double> p = new LinkedHashMap<>();
                Set<Triple> term = new LinkedHashSet<>();
                for (int i = 0; i < n; i++) {
                    Triple x = TestConditioningBounds.t("rounding" + i);
                    p.put(x, probability);
                    term.add(x);
                }
                BigDecimal product = new BigDecimal(probability).pow(n);
                ConflictComponents cc = new ConflictComponents(List.of(term), p::get, 0);
                TestConsistencyBounds.assertContainsExactly(BigDecimal.ONE.subtract(product), cc.consistencyEstimate(),
                        "consistency p=" + probability + ", n=" + n);
                Triple y = TestConditioningBounds.t("y");
                Triple z = TestConditioningBounds.t("z");
                p.put(y, 0.5);
                p.put(z, 1e-100);
                term.add(y);
                BigDecimal q = new BigDecimal(1e-100);
                BigDecimal joint = product.multiply(new BigDecimal(0.5)).multiply(BigDecimal.ONE.subtract(q));
                BigDecimal cons = BigDecimal.ONE.subtract(new BigDecimal(0.5).multiply(q));
                cc = new ConflictComponents(List.of(Set.of(y, z)), p::get, 0);
                Estimate result = cc.conditionalEstimate(List.of(term), () -> null);
                // Cross multiplication avoids rounding the reference conditional probability.
                assertTrue(new BigDecimal(result.lower()).multiply(cons).compareTo(joint) <= 0);
                assertTrue(new BigDecimal(result.upper()).multiply(cons).compareTo(joint) >= 0);
            }
        }
    }

    @Test
    public void logarithmicBoundsSurviveUnderflow() {
        Map<Triple, Double> p = new LinkedHashMap<>();
        List<Set<Triple>> bottom = new ArrayList<>();
        for (int i = 0; i < 2000; i++) {
            Triple t = TestConditioningBounds.t("underflow" + i);
            p.put(t, 0.5);
            bottom.add(Set.of(t));
        }
        double[] bounds = new ConflictComponents(bottom, p::get, 0).log10ConsistencyBounds();
        BigDecimal truth = new BigDecimal("0.3010299956639811952137388947244930267681898814621085")
                .multiply(BigDecimal.valueOf(-2000));
        assertTrue(new BigDecimal(bounds[0]).compareTo(truth) < 0);
        assertTrue(new BigDecimal(bounds[1]).compareTo(truth) > 0);
    }

    @Test
    public void intervalProductsAndRatiosIncludeAccumulatedError() {
        LogBounds numerator = LogBounds.ONE;
        BigDecimal exact = BigDecimal.ONE;
        for (int i = 0; i < 1000; i++) {
            numerator = numerator.multiply(LogBounds.probability(0.999));
            exact = exact.multiply(new BigDecimal(0.999));
        }
        TestConsistencyBounds.assertContainsExactly(exact, numerator.probabilityBounds(), "product");
        LogBounds denominator = LogBounds.probability(0.8);
        Estimate divided = numerator.divide(denominator);
        BigDecimal truth = exact.divide(new BigDecimal(0.8), new MathContext(100));
        TestConsistencyBounds.assertContainsExactly(truth, divided, "ratio");
    }
}
