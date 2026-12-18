package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.*;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;

public class TestLineageCnf {
    private static final List<Triple> EVENTS = List.of(event("a"), event("b"), event("c"));
    private static final double[] WEIGHTS = {.5, .4, .6};
    private static Triple event(String name) { return Triple.create(NodeFactory.createURI("urn:" + name), NodeFactory.createURI("urn:p"), NodeFactory.createURI("urn:o")); }
    private static double weight(Triple fact) { return WEIGHTS[EVENTS.indexOf(fact)]; }
    private static BitSet term(int... bits) { BitSet result = new BitSet(); for (int bit : bits) result.set(bit); return result; }
    private static Dnf query() { return Dnf.of(EVENTS, List.of(term(0), term(1, 2))); }
    private static Dnf conflict() { return Dnf.of(EVENTS, List.of(term(0, 2))); }

    @Test void sharedPremisesHaveOneProbabilityVariable() {
        assertEquals(.62, enumerate(LineageCnf.conjunction(query(), null, TestLineageCnf::weight)), 1e-12);
        assertEquals(.7, enumerate(LineageCnf.conjunction(null, conflict(), TestLineageCnf::weight)), 1e-12);
        assertEquals(.32, enumerate(LineageCnf.conjunction(query(), conflict(), TestLineageCnf::weight)), 1e-12);
    }

    @Test void constantsAndEmptyFormulaHaveExactCounts() {
        Dnf no = Dnf.of(List.of(), List.of()), yes = Dnf.of(List.of(), List.of(new BitSet()));
        assertEquals(0, enumerate(LineageCnf.conjunction(no, null, TestLineageCnf::weight)));
        assertEquals(1, enumerate(LineageCnf.conjunction(yes, no, TestLineageCnf::weight)));
        assertEquals(0, enumerate(LineageCnf.conjunction(null, yes, TestLineageCnf::weight)));
        assertEquals(1, enumerate(LineageCnf.conjunction(null, null, TestLineageCnf::weight)));
    }

    @Test void actualCounterAgreesWithSharedEventEnumeration() {
        TestExternalCounter.assumeCounter();
        long before = ExternalCounter.statistics().get("solved").longValue();
        assertEquals(.62, ExternalCounter.count(LineageCnf.conjunction(query(), null, TestLineageCnf::weight), false, 120).orElseThrow(), 1e-12);
        assertEquals(.7, ExternalCounter.count(LineageCnf.conjunction(null, conflict(), TestLineageCnf::weight), false, 120).orElseThrow(), 1e-12);
        assertEquals(.32, ExternalCounter.count(LineageCnf.conjunction(query(), conflict(), TestLineageCnf::weight), false, 120).orElseThrow(), 1e-12);
        assertEquals(before + 3, ExternalCounter.statistics().get("solved").longValue());
    }

    private static double enumerate(WeightedCnf cnf) {
        assertTrue(cnf.variables() < 20);
        double[][] weights = new double[cnf.variables() + 1][2];
        for (double[] pair : weights) java.util.Arrays.fill(pair, 1);
        List<int[]> clauses = new ArrayList<>();
        for (String line : cnf.dimacs().split("\n")) {
            String[] fields = line.split("\\s+");
            if (line.startsWith("c p weight")) {
                int literal = Integer.parseInt(fields[3]);
                weights[Math.abs(literal)][literal > 0 ? 1 : 0] = Double.parseDouble(fields[4]);
            } else if (!line.startsWith("p ") && !line.startsWith("c ")) {
                int[] clause = new int[fields.length - 1];
                for (int i = 0; i < clause.length; i++) clause[i] = Integer.parseInt(fields[i]);
                clauses.add(clause);
            }
        }
        double sum = 0;
        for (int world = 0; world < 1 << cnf.variables(); world++) {
            int mask = world;
            if (!clauses.stream().allMatch(c -> java.util.Arrays.stream(c).anyMatch(l -> ((mask & 1 << (Math.abs(l) - 1)) != 0) == (l > 0)))) continue;
            double p = 1;
            for (int v = 1; v <= cnf.variables(); v++) p *= weights[v][(world >> (v - 1)) & 1];
            sum += p;
        }
        return sum;
    }
}
