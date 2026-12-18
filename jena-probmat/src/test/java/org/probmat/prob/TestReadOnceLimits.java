package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;

public class TestReadOnceLimits {
    private static List<Triple> variables(int n) {
        List<Triple> result = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            result.add(Triple.create(NodeFactory.createURI("urn:v:" + i),
                    NodeFactory.createURI("urn:p"), NodeFactory.createURI("urn:o")));
        }
        return result;
    }

    private static BitSet range(int from, int to) {
        BitSet result = new BitSet();
        result.set(from, to);
        return result;
    }

    @Test
    public void longIndependentTermsDoNotNeedACooccurrenceMatrix() {
        List<Triple> variables = variables(12_000);
        for (List<BitSet> terms : List.of(List.of(range(0, 12_000)),
                List.of(range(0, 6_000), range(6_000, 12_000)))) {
            Dnf dnf = Dnf.of(variables, terms);
            ReadOnce.Result result = ReadOnce.test(dnf, terms.size());
            assertEquals(ReadOnce.Verdict.READ_ONCE, result.verdict());
            double[] p = new double[variables.size()];
            Arrays.fill(p, 0.9999);
            assertEquals(ExactDnf.probability(dnf.terms(), p), result.formula().probability(t -> 0.9999), 1e-14);
        }
    }

    @Test
    public void aLargeOverlappingFormulaCanFallBackToExactEvaluation() {
        List<Triple> variables = variables(12_000);
        BitSet first = range(0, 6_000);
        BitSet second = range(6_000, 12_000);
        second.set(0);
        Dnf dnf = Dnf.of(variables, List.of(first, second));
        assertEquals(ReadOnce.Verdict.TOO_LARGE, ReadOnce.test(dnf, 2).verdict());
        double[] p = new double[variables.size()];
        Arrays.fill(p, 0.9999);
        double expected = p[0] * Probability.union(Math.pow(p[0], 5_999), Math.pow(p[0], 6_000));
        assertEquals(expected, ExactDnf.probability(dnf.terms(), p), 1e-13);
    }

    @Test
    public void constantsAndTermCapsArePreserved() {
        assertEquals(0.0, ReadOnce.test(Dnf.of(List.of(), List.of()), 1).formula().probability(t -> 0.5));
        assertEquals(1.0, ReadOnce.test(Dnf.of(List.of(), List.of(new BitSet())), 1).formula().probability(t -> 0.5));
        assertEquals(ReadOnce.Verdict.TOO_LARGE,
                ReadOnce.test(Dnf.of(variables(2), List.of(range(0, 1), range(1, 2))), 1).verdict());
    }
}
