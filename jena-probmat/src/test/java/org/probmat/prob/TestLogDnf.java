package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;

/** ln Pr(DNF false) against world enumeration, near 0 and near 1, and below the smallest double. */
public class TestLogDnf {
    static Triple var(int i) {
        return Triple.create(NodeFactory.createURI("urn:x:" + i), NodeFactory.createURI("urn:p"),
                NodeFactory.createURI("urn:o"));
    }

    static List<Triple> vars(int n) {
        List<Triple> out = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            out.add(var(i));
        }
        return out;
    }

    static BitSet term(int... vs) {
        BitSet b = new BitSet();
        for (int v : vs) {
            b.set(v);
        }
        return b;
    }

    /** Pr(no term holds) by enumerating the 2^n worlds. */
    static double falseByWorlds(List<BitSet> terms, double[] p) {
        int n = p.length;
        double sum = 0.0;
        for (long w = 0; w < 1L << n; w++) {
            BitSet world = BitSet.valueOf(new long[] {w});
            boolean holds = false;
            for (BitSet t : terms) {
                BitSet c = (BitSet) t.clone();
                c.andNot(world);
                if (c.isEmpty()) {
                    holds = true;
                    break;
                }
            }
            if (!holds) {
                double weight = 1.0;
                for (int v = 0; v < n; v++) {
                    weight *= world.get(v) ? p[v] : 1.0 - p[v];
                }
                sum += weight;
            }
        }
        return sum;
    }

    static double logFalse(List<BitSet> terms, double[] p) {
        List<Triple> vs = vars(p.length);
        Map<Triple, Double> prob = new HashMap<>();
        for (int i = 0; i < p.length; i++) {
            prob.put(vs.get(i), p[i]);
        }
        return LogDnf.logFalse(Dnf.of(vs, terms), prob::get);
    }

    @Test
    public void randomFormulasMatchWorldEnumeration() {
        Random rnd = new Random(20261002);
        for (int round = 0; round < 2000; round++) {
            int n = 1 + rnd.nextInt(10);
            double[] p = new double[n];
            for (int v = 0; v < n; v++) {
                double u = rnd.nextDouble();
                p[v] = u < 0.08 ? 1.0 : u < 0.12 ? 0.0 : 0.01 + 0.98 * rnd.nextDouble();
            }
            List<BitSet> terms = new ArrayList<>();
            int m = 1 + rnd.nextInt(10);
            for (int i = 0; i < m; i++) {
                BitSet t = new BitSet();
                int k = 1 + rnd.nextInt(Math.min(n, 4));
                while (t.cardinality() < k) {
                    t.set(rnd.nextInt(n));
                }
                terms.add(t);
            }
            double expected = falseByWorlds(terms, p);
            double got = logFalse(terms, p);
            if (expected == 0.0) {
                assertEquals(Double.NEGATIVE_INFINITY, got, 0.0, "round " + round + ": " + terms);
            } else {
                assertEquals(Math.log(expected), got, 1e-12, "round " + round + ": " + terms);
            }
        }
    }

    /** AND of ORs and deeper read-once formulas with more than eight terms, which take the read-once evaluation. */
    @Test
    public void readOnceFormulasMatchWorldEnumeration() {
        Random rnd = new Random(7);
        List<List<BitSet>> formulas = new ArrayList<>();
        // (x0 | x1 | x2) & (x3 | x4 | x5) & (x6 | x7): 18 terms
        List<BitSet> andOfOrs = new ArrayList<>();
        for (int a : new int[] {0, 1, 2}) {
            for (int b : new int[] {3, 4, 5}) {
                for (int c : new int[] {6, 7}) {
                    andOfOrs.add(term(a, b, c));
                }
            }
        }
        formulas.add(andOfOrs);
        // x0 | (x1 & (x2 | x3 | x4) & (x5 | x6 | x7)) | x8 x9: 1 + 9 + 1 terms
        List<BitSet> nested = new ArrayList<>(List.of(term(0), term(8, 9)));
        for (int a : new int[] {2, 3, 4}) {
            for (int b : new int[] {5, 6, 7}) {
                nested.add(term(1, a, b));
            }
        }
        formulas.add(nested);
        for (List<BitSet> f : formulas) {
            for (int round = 0; round < 50; round++) {
                double[] p = new double[10];
                for (int v = 0; v < p.length; v++) {
                    p[v] = 0.01 + 0.98 * rnd.nextDouble();
                }
                assertEquals(Math.log(falseByWorlds(f, p)), logFalse(f, p), 1e-12, f.toString());
            }
        }
    }

    /** Pr(false) close to 0 and close to 1 keeps its relative precision, where 1 - Pr(true) would not. */
    @Test
    public void noCancellation() {
        List<BitSet> twenty = new ArrayList<>();
        double[] p = new double[20];
        for (int v = 0; v < 20; v++) {
            twenty.add(term(v));
            p[v] = 0.9;
        }
        assertEquals(20 * Math.log1p(-0.9), logFalse(twenty, p), 1e-12);

        double tiny = 1e-10;
        double[] q = {tiny, tiny, tiny, tiny, tiny};
        double got = logFalse(List.of(term(0, 1, 2, 3, 4)), q);
        assertEquals(-Math.pow(tiny, 5), got, 1e-62);

        double nearOne = 1.0 - 1e-12;
        double[] r = {nearOne, nearOne};
        assertEquals(Math.log((1.0 - nearOne) * (1.0 + nearOne)), logFalse(List.of(term(0, 1)), r), 1e-12);
    }

    /**
     * One connected DNF whose falsity is far below the smallest double: x1 x2 | x2 x3 | ... | x999 x1000 with p = 0.99,
     * against the transfer recurrence in log space.
     */
    @Test
    public void chainBelowTheSmallestDouble() {
        int n = 1000;
        double[] p = new double[n];
        List<BitSet> chain = new ArrayList<>();
        for (int v = 0; v < n; v++) {
            p[v] = 0.99;
            if (v + 1 < n) {
                chain.add(term(v, v + 1));
            }
        }
        double expected = chainLogFalse(p);
        assertTrue(expected / Math.log(10) < -300, "1e" + expected / Math.log(10));
        double got = logFalse(chain, p);
        assertEquals(expected, got, Math.abs(expected) * 1e-12);
    }

    /** ln Pr(no two neighbours of the chain hold), by the recurrence over the last variable. */
    static double chainLogFalse(double[] p) {
        double off = Math.log1p(-p[0]);
        double on = Math.log(p[0]);
        for (int v = 1; v < p.length; v++) {
            double nextOff = LogDnf.logAddExp(off, on) + Math.log1p(-p[v]);
            double nextOn = off + Math.log(p[v]);
            off = nextOff;
            on = nextOn;
        }
        return LogDnf.logAddExp(off, on);
    }

    @Test
    public void certainAndImpossibleVariables() {
        double[] p = {1.0, 0.0, 0.5};
        assertEquals(Double.NEGATIVE_INFINITY, logFalse(List.of(term(0)), p), 0.0);
        assertEquals(0.0, logFalse(List.of(term(1), term(1, 2)), p), 0.0);
        assertEquals(Math.log(0.5), logFalse(List.of(term(0, 2), term(1)), p), 1e-15);
        assertEquals(0.0, logFalse(List.of(), p), 0.0);
    }

    @Test
    public void budgetIsEnforced() {
        int n = 30;
        List<BitSet> terms = new ArrayList<>();
        Random rnd = new Random(3);
        for (int i = 0; i < 120; i++) {
            terms.add(term(rnd.nextInt(n), rnd.nextInt(n), rnd.nextInt(n)));
        }
        List<Triple> vs = vars(n);
        assertThrows(NotComputed.class, () -> LogDnf.logFalse(Dnf.of(vs, terms), t -> 0.5, 10));
    }
}
