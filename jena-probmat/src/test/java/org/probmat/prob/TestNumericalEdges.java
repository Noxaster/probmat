package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.BitSet;
import java.util.List;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.closure.BlockBounds;
import org.probmat.closure.CoreReducer;
import org.probmat.closure.TwoTerminal;

public class TestNumericalEdges {
    private static BitSet term(int... variables) {
        BitSet out = new BitSet();
        for (int v : variables) {
            out.set(v);
        }
        return out;
    }

    @Test
    public void independentUnionsRetainTinyProbabilities() {
        List<BitSet> terms = List.of(term(0), term(1));
        double[] p = {1e-20, 1e-20};
        List<Triple> variables = List.of(Triple.create(NodeFactory.createURI("urn:a"),
                NodeFactory.createURI("urn:p"), NodeFactory.createURI("urn:o")),
                Triple.create(NodeFactory.createURI("urn:b"), NodeFactory.createURI("urn:p"), NodeFactory.createURI("urn:o")));
        assertEquals(2e-20, ExactDnf.probability(terms, p), 1e-34);
        assertEquals(2e-20, ReadOnce.test(Dnf.of(variables, terms), 100).formula().probability(t -> 1e-20), 1e-34);
        Estimate estimate = DnfBounds.estimate(terms, p, 0);
        assertEquals(Estimate.Method.EXACT, estimate.method());
        assertEquals(2e-20, estimate.lower(), 1e-34);
    }

    @Test
    public void overlappingTinyTermsKeepBoundsWithoutClaimingExactness() {
        List<BitSet> terms = List.of(term(0, 1), term(0, 2));
        double[] p = {0.5, 1e-20, 1e-20};
        Estimate estimate = DnfBounds.estimate(terms, p, 0);
        assertEquals(Estimate.Method.BOUNDS, estimate.method());
        assertTrue(estimate.lower() > 0);
        assertTrue(estimate.lower() <= 1e-20 && estimate.upper() >= 1e-20, estimate.toString());
        assertEquals(1e-20, ExactDnf.probability(terms, p), 1e-34);
    }

    @Test
    public void parallelClosureEdgesAndSelfReachabilityRetainTinyProbabilities() {
        int[][] edges = {{0, 1}, {0, 1}};
        double[] p = {1e-20, 1e-20};
        TwoTerminal directed = new TwoTerminal(2, edges, true);
        assertEquals(2e-20, directed.reliabilityCached(0, 1, p), 1e-34);
        assertEquals(2e-20, CoreReducer.reduce(edges, p, true, 0, 1).q()[0], 1e-34);
        assertEquals(2e-20, new TwoTerminal(2, edges, false).selfReliability(0, p), 1e-34);
        Estimate bound = new BlockBounds(edges, true, p).bounds(0, 1, 1, 0);
        assertEquals(Estimate.Method.BOUNDS, bound.method());
        assertTrue(bound.lower() <= 2e-20 && bound.upper() >= 2e-20, bound.toString());
    }
}
