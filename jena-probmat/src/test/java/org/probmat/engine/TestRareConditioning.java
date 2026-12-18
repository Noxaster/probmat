package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import java.math.BigDecimal;
import java.math.MathContext;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.Dnf;
import org.probmat.prob.JointDnf;
import org.probmat.prob.NotComputed;

public class TestRareConditioning {
    @Test
    public void rareAnswerSurvivesNearlyCertainConflicts() {
        Triple x = TestConflictComponents.triple("x");
        Triple y = TestConflictComponents.triple("y");
        Triple z = TestConflictComponents.triple("z");
        Map<Triple, Double> p = Map.of(x, 1e-20, y, Math.nextDown(1.0), z, Math.nextDown(1.0));
        ConflictComponents cc = new ConflictComponents(List.of(Set.of(y, z), Set.of(x, z)), p::get);
        assertEquals(5e-21, cc.conditional(List.of(Set.of(x)), () -> p.get(x)), 1e-33);
        assertEquals(0.0, cc.conditional(List.of(Set.of(x, z)), () -> 0.0), 0.0);
    }

    private static List<Set<Triple>> randomTerms(Random rnd, List<Triple> variables) {
        List<Set<Triple>> terms = new ArrayList<>();
        for (int i = 0, n = rnd.nextInt(5); i < n; i++) {
            Set<Triple> term = new LinkedHashSet<>();
            for (Triple v : variables) {
                if (rnd.nextBoolean()) {
                    term.add(v);
                }
            }
            terms.add(term);
        }
        return terms;
    }

    private static boolean holds(List<Set<Triple>> terms, Set<Triple> world) {
        return terms.stream().anyMatch(world::containsAll);
    }

    @Test
    public void extremeProbabilitiesAgreeWithHighPrecisionWorldEnumeration() {
        Random rnd = new Random(20261002);
        MathContext precision = new MathContext(100);
        double[] choices = {0, 1e-40, 1e-20, 0.3, 0.9, Math.nextDown(1.0), 1};
        for (int round = 0; round < 200; round++) {
            List<Triple> variables = new ArrayList<>();
            Map<Triple, Double> p = new HashMap<>();
            for (int i = 0; i < 6; i++) {
                Triple v = TestConflictComponents.triple("v" + i);
                variables.add(v);
                p.put(v, choices[rnd.nextInt(choices.length)]);
            }
            List<Set<Triple>> f = randomTerms(rnd, variables);
            List<Set<Triple>> q = randomTerms(rnd, variables);
            BigDecimal numerator = BigDecimal.ZERO;
            BigDecimal denominator = BigDecimal.ZERO;
            BigDecimal unconditional = BigDecimal.ZERO;
            for (int mask = 0; mask < 64; mask++) {
                Set<Triple> world = new LinkedHashSet<>();
                BigDecimal weight = BigDecimal.ONE;
                for (int i = 0; i < 6; i++) {
                    Triple v = variables.get(i);
                    BigDecimal pv = new BigDecimal(p.get(v));
                    boolean on = (mask & (1 << i)) != 0;
                    if (on) {
                        world.add(v);
                    }
                    weight = weight.multiply(on ? pv : BigDecimal.ONE.subtract(pv), precision);
                }
                if (holds(f, world)) {
                    unconditional = unconditional.add(weight, precision);
                }
                if (!holds(q, world)) {
                    denominator = denominator.add(weight, precision);
                    if (holds(f, world)) {
                        numerator = numerator.add(weight, precision);
                    }
                }
            }
            ConflictComponents cc = new ConflictComponents(q, p::get);
            assertEquals(denominator.signum() > 0, cc.consistent());
            if (cc.consistent()) {
                double expected = numerator.divide(denominator, precision).doubleValue();
                double raw = unconditional.doubleValue();
                assertEquals(expected, cc.conditional(f, () -> raw), expected * 2e-12, "round " + round);
            }
        }
    }

    @Test
    public void jointEvaluationRespectsItsExpansionBudget() {
        Triple x = TestConflictComponents.triple("x");
        BitSet bit = new BitSet();
        bit.set(0);
        Dnf f = Dnf.of(List.of(x), List.of(bit));
        Dnf q = Dnf.of(List.of(), List.of());
        assertThrows(NotComputed.class, () -> JointDnf.logProbability(f, q, t -> 0.5, 0));
    }
}
