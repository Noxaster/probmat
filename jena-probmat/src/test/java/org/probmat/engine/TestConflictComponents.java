package org.probmat.engine;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.LogDnf;

/**
 * Conditioning by the components of bottom against world enumeration: hundreds of independent components with
 * Pr(cons) below 1e-300, certain and impossible triples that must not join components, and one component whose own
 * consistency is below the smallest double.
 */
public class TestConflictComponents {
    static Triple triple(String name) {
        return Triple.create(NodeFactory.createURI("urn:t:" + name), NodeFactory.createURI("urn:p"),
                NodeFactory.createURI("urn:o"));
    }

    /** The probability of a formula given as clauses, with cons the clauses of bottom, by enumerating the worlds. */
    static double[] byWorlds(List<Set<Triple>> lineage, List<Set<Triple>> bottom, Map<Triple, Double> p) {
        Set<Triple> vs = new LinkedHashSet<>();
        lineage.forEach(vs::addAll);
        bottom.forEach(vs::addAll);
        List<Triple> free = new ArrayList<>();
        for (Triple t : vs) {
            if (p.get(t) > 0.0 && p.get(t) < 1.0) {
                free.add(t);
            }
        }
        assertTrue(free.size() <= 22, "too many variables to enumerate: " + free.size());
        double both = 0.0;
        double cons = 0.0;
        double phi = 0.0;
        for (long w = 0; w < 1L << free.size(); w++) {
            Map<Triple, Boolean> world = new HashMap<>();
            double weight = 1.0;
            for (int i = 0; i < free.size(); i++) {
                boolean on = (w >> i & 1) == 1;
                world.put(free.get(i), on);
                weight *= on ? p.get(free.get(i)) : 1.0 - p.get(free.get(i));
            }
            boolean f = holds(lineage, world, p);
            boolean c = !holds(bottom, world, p);
            phi += f ? weight : 0.0;
            cons += c ? weight : 0.0;
            both += f && c ? weight : 0.0;
        }
        return new double[] {phi, cons, both};
    }

    static boolean holds(List<Set<Triple>> dnf, Map<Triple, Boolean> world, Map<Triple, Double> p) {
        for (Set<Triple> c : dnf) {
            boolean all = true;
            for (Triple t : c) {
                double q = p.get(t);
                all &= q >= 1.0 || (q > 0.0 && world.get(t));
            }
            if (all) {
                return true;
            }
        }
        return false;
    }

    /**
     * 500 blocks of one to four uncertain triples, each with its own clauses of bottom: a unit clause or a path of
     * pairs, some of them extended by a certain triple shared by all blocks, and clauses through an impossible triple
     * between blocks, which hold in no world. The blocks are the components. Lineages mix triples of up to two blocks
     * with free triples and the certain triple.
     */
    @Test
    public void hundredsOfComponentsBelowTheSmallestDouble() {
        Random rnd = new Random(20261002);
        Map<Triple, Double> p = new HashMap<>();
        Triple certain = triple("certain");
        Triple impossible = triple("impossible");
        p.put(certain, 1.0);
        p.put(impossible, 0.0);
        List<List<Triple>> blocks = new ArrayList<>();
        List<List<Set<Triple>>> blockClauses = new ArrayList<>();
        List<Set<Triple>> bottom = new ArrayList<>();
        for (int b = 0; b < 500; b++) {
            int n = 1 + rnd.nextInt(4);
            List<Triple> ts = new ArrayList<>();
            for (int i = 0; i < n; i++) {
                Triple t = triple("b" + b + "_" + i);
                p.put(t, 0.6 + 0.37 * rnd.nextDouble());
                ts.add(t);
            }
            List<Set<Triple>> cl = new ArrayList<>();
            if (n == 1) {
                cl.add(Set.of(ts.get(0)));
            } else {
                for (int i = 0; i + 1 < n; i++) {
                    Set<Triple> c = new LinkedHashSet<>(List.of(ts.get(i), ts.get(i + 1)));
                    if (rnd.nextInt(3) == 0) {
                        c.add(certain);
                    }
                    cl.add(c);
                }
            }
            blocks.add(ts);
            blockClauses.add(cl);
            bottom.addAll(cl);
        }
        for (int i = 0; i < 100; i++) {
            Triple a = blocks.get(rnd.nextInt(500)).get(0);
            Triple b = blocks.get(rnd.nextInt(500)).get(0);
            bottom.add(new LinkedHashSet<>(List.of(a, b, impossible)));
        }
        List<Triple> freeTriples = new ArrayList<>();
        for (int i = 0; i < 300; i++) {
            Triple t = triple("free" + i);
            p.put(t, 0.05 + 0.9 * rnd.nextDouble());
            freeTriples.add(t);
        }

        ConflictComponents cc = new ConflictComponents(bottom, p::get);
        assertTrue(cc.consistent());
        assertEquals(500, cc.size());
        double expectedLog = 0.0;
        for (List<Set<Triple>> cl : blockClauses) {
            expectedLog += Math.log(byWorlds(List.of(), cl, p)[1]);
        }
        assertTrue(expectedLog / Math.log(10) < -300, "1e" + expectedLog / Math.log(10));
        assertEquals(expectedLog, cc.logConsistency(), Math.abs(expectedLog) * 1e-12);
        assertEquals(0.0, cc.consistency(), 0.0);

        int touched = 0;
        for (int round = 0; round < 2000; round++) {
            List<Integer> chosen = new ArrayList<>();
            int k = rnd.nextInt(3);
            while (chosen.size() < k) {
                int b = rnd.nextInt(500);
                if (!chosen.contains(b)) {
                    chosen.add(b);
                }
            }
            Set<Triple> distinct = new LinkedHashSet<>();
            for (int b : chosen) {
                distinct.addAll(blocks.get(b));
            }
            for (int i = 0; i < 3; i++) {
                distinct.add(freeTriples.get(rnd.nextInt(freeTriples.size())));
            }
            if (rnd.nextInt(4) == 0) {
                distinct.add(certain);
            }
            List<Triple> pool = new ArrayList<>(distinct);
            List<Set<Triple>> lineage = new ArrayList<>();
            int m = 1 + rnd.nextInt(3);
            for (int i = 0; i < m; i++) {
                Set<Triple> c = new LinkedHashSet<>();
                int size = 1 + rnd.nextInt(3);
                while (c.size() < Math.min(size, pool.size())) {
                    c.add(pool.get(rnd.nextInt(pool.size())));
                }
                lineage.add(c);
            }
            List<Set<Triple>> relevant = new ArrayList<>();
            for (int b : chosen) {
                if (lineage.stream().anyMatch(c -> c.stream().anyMatch(blocks.get(b)::contains))) {
                    relevant.addAll(blockClauses.get(b));
                }
            }
            double[] w = byWorlds(lineage, relevant, p);
            double expected = w[2] / w[1];
            boolean[] untouchedAsked = new boolean[1];
            double got = cc.conditional(lineage, () -> {
                untouchedAsked[0] = true;
                return w[0];
            });
            assertEquals(expected, got, 1e-12, "round " + round + ": " + lineage);
            assertEquals(relevant.isEmpty() && !isCertain(lineage, p), untouchedAsked[0],
                    "round " + round + ": Pr(phi) is asked for exactly when no component is touched");
            touched += relevant.isEmpty() ? 0 : 1;
        }
        assertTrue(touched > 500, "lineages that touch a component: " + touched);
    }

    private static boolean isCertain(List<Set<Triple>> lineage, Map<Triple, Double> p) {
        return lineage.stream().anyMatch(c -> c.stream().allMatch(t -> p.get(t) >= 1.0));
    }

    /** Certain triples are dropped before the components are formed, and clauses with an impossible triple too. */
    @Test
    public void certainAndImpossibleTriplesJoinNothing() {
        Triple a = triple("a");
        Triple b = triple("b");
        Triple c = triple("c");
        Triple d = triple("d");
        Triple k = triple("k");
        Triple z = triple("z");
        Map<Triple, Double> p = Map.of(a, 0.5, b, 0.4, c, 0.3, d, 0.2, k, 1.0, z, 0.0);
        ConflictComponents cc = new ConflictComponents(List.of(Set.of(a, k), Set.of(b, k), Set.of(a, z),
                Set.of(c, d, z)), p::get);
        assertEquals(2, cc.size());
        assertEquals(Math.log(0.5) + Math.log(0.6), cc.logConsistency(), 1e-15);
        assertTrue(cc.touched(List.of(Set.of(c), Set.of(d))).isEmpty());
        assertEquals(0.25, cc.conditional(List.of(Set.of(c, d)), () -> 0.25), 0.0);
        assertEquals(0.0, cc.conditional(List.of(Set.of(a)), () -> 0.5), 1e-15);
        assertEquals(1.0, cc.conditional(List.of(Set.of(a), Set.of(k)), () -> 1.0), 0.0);
    }

    /** A clause of certain triples only: Pr(cons) = 0, and conditioning is undefined. */
    @Test
    public void certainClauseMakesConsistencyZero() {
        Triple a = triple("a");
        Triple k = triple("k");
        Map<Triple, Double> p = Map.of(a, 0.5, k, 1.0);
        ConflictComponents cc = new ConflictComponents(List.of(Set.of(a), Set.of(k)), p::get);
        assertTrue(!cc.consistent());
        assertEquals(0.0, cc.consistency(), 0.0);
        assertEquals(Double.NEGATIVE_INFINITY, cc.logConsistency(), 0.0);
        assertThrows(IllegalStateException.class, () -> cc.conditional(List.of(Set.of(a)), () -> 0.5));
    }

    /**
     * One component, the chain x0 x1 | x1 x2 | ... | x998 x999 with p = 0.99, whose own Pr(cons) is below the smallest
     * double, against the forward and backward recurrences of the chain in log space.
     */
    @Test
    public void oneComponentBelowTheSmallestDouble() {
        int n = 1000;
        double[] p = new double[n];
        List<Triple> x = new ArrayList<>();
        Map<Triple, Double> prob = new HashMap<>();
        List<Set<Triple>> bottom = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            p[i] = 0.99;
            x.add(triple("x" + i));
            prob.put(x.get(i), p[i]);
            if (i > 0) {
                bottom.add(Set.of(x.get(i - 1), x.get(i)));
            }
        }
        Triple free = triple("free");
        prob.put(free, 0.3);
        ConflictComponents cc = new ConflictComponents(bottom, prob::get);
        assertEquals(1, cc.size());
        double logCons = chain(p, new BitSet());
        assertTrue(logCons / Math.log(10) < -300, "1e" + logCons / Math.log(10));
        assertEquals(logCons, cc.logConsistency(), Math.abs(logCons) * 1e-12);

        for (int[] ors : new int[][] {{500}, {0}, {999}, {250, 750}, {10, 11}}) {
            BitSet off = new BitSet();
            List<Set<Triple>> lineage = new ArrayList<>();
            for (int i : ors) {
                off.set(i);
                lineage.add(Set.of(x.get(i)));
            }
            double expected = -Math.expm1(chain(p, off) - logCons);
            assertEquals(expected, cc.conditional(lineage, () -> Double.NaN), 1e-9, java.util.Arrays.toString(ors));
        }
        double withFree = 0.3 * -Math.expm1(chain(p, bit(500)) - logCons);
        assertEquals(withFree, cc.conditional(List.of(Set.of(x.get(500), free)), () -> Double.NaN), 1e-9);
    }

    private static BitSet bit(int i) {
        BitSet b = new BitSet();
        b.set(i);
        return b;
    }

    /** ln Pr(no two neighbours hold and the variables in off are false), by the recurrence over the last variable. */
    static double chain(double[] p, BitSet off) {
        double lo = Math.log1p(-p[0]);
        double hi = off.get(0) ? Double.NEGATIVE_INFINITY : Math.log(p[0]);
        for (int v = 1; v < p.length; v++) {
            double nextLo = LogDnf.logAddExp(lo, hi) + Math.log1p(-p[v]);
            double nextHi = off.get(v) ? Double.NEGATIVE_INFINITY : lo + Math.log(p[v]);
            lo = nextLo;
            hi = nextHi;
        }
        return LogDnf.logAddExp(lo, hi);
    }
}
