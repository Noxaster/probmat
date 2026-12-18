package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;

public class TestJointDnf {
    private static Triple variable(int i) {
        return Triple.create(NodeFactory.createURI("urn:v" + i), NodeFactory.createURI("urn:p"),
                NodeFactory.createURI("urn:o"));
    }

    private static BitSet term(int... indices) {
        BitSet t = new BitSet();
        for (int i : indices) {
            t.set(i);
        }
        return t;
    }

    @Test
    public void sharedFactorWithThousandsOfIndependentBranchesNeedsOnlyTwoExpansionSteps() {
        int n = 3072;
        List<Triple> vars = new ArrayList<>();
        for (int i = 0; i < n + 2; i++) {
            vars.add(variable(i));
        }
        List<BitSet> terms = new ArrayList<>();
        for (int i = 2; i < n + 2; i++) {
            terms.add(term(0, i));
        }
        Dnf positive = Dnf.of(vars, terms);
        Dnf forbidden = Dnf.of(vars, List.of(term(0, 1)));
        double logJoint = JointDnf.logProbability(positive, forbidden,
                v -> v.equals(vars.get(0)) || v.equals(vars.get(1)) ? 0.5 : 0.01, 2);
        double expected = -Math.expm1(n * Math.log1p(-0.01)) / 3;
        assertEquals(expected, Math.exp(logJoint - Math.log(0.75)), 2e-14);
    }

    @Test
    public void independentConjunctionsKeepTheirLogProbabilityEvenBelowDoubleRange() {
        List<Triple> vars = List.of(variable(0), variable(1), variable(2), variable(3), variable(4));
        Dnf positive = Dnf.of(vars, List.of(term(0, 1), term(2, 3)));
        Dnf forbidden = Dnf.of(vars, List.of(term(4)));
        double result = JointDnf.logProbability(positive, forbidden,
                v -> v.equals(vars.get(4)) ? 0.5 : 1e-200, 1);
        assertEquals(2 * Math.log(1e-200), result, 1e-12);
    }
}
