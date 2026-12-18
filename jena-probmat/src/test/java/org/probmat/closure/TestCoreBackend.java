package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.util.ArrayList;
import java.util.List;
import java.util.OptionalDouble;
import java.util.Random;

import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.ExternalCounter;
import org.probmat.prob.NotComputed;

/**
 * The core back end: the worklist reduction keeps the reliability, the non-reachability CNF counts it exactly, the
 * bounds hold and tighten with more paths, and TwoTerminal's estimates cover blocks and cores beyond the limits.
 */
public class TestCoreBackend {

    record Graph(int n, int[][] edges, boolean directed, double[] p, int s, int t) {}

    static Graph random(Random rnd, boolean directed, int maxEdges) {
        int n = 4 + rnd.nextInt(4);
        List<int[]> list = new ArrayList<>();
        for (int u = 0; u < n; u++) {
            for (int v = 0; v < n; v++) {
                if (u != v && (directed || u < v) && rnd.nextDouble() < 0.5 && list.size() < maxEdges) {
                    list.add(new int[] {u, v});
                }
            }
        }
        if (rnd.nextDouble() < 0.3 && !list.isEmpty()) {
            list.add(list.get(rnd.nextInt(list.size())).clone());
        }
        int[][] edges = list.toArray(new int[0][]);
        double[] p = TestTwoTerminal.probabilities(rnd, edges.length);
        if (edges.length > 0 && rnd.nextDouble() < 0.2) {
            p[rnd.nextInt(edges.length)] = 1.0;
        }
        int s = rnd.nextInt(n);
        int t = (s + 1 + rnd.nextInt(n - 1)) % n;
        return new Graph(n, edges, directed, p, s, t);
    }

    static double exact(Graph g) {
        return TwoTerminal.enumerate(g.n(), g.edges(), g.directed(), g.s(), g.t(), g.p());
    }

    @Test
    public void reducerKeepsTheReliability() {
        Random rnd = new Random(41);
        int reduced = 0;
        for (int round = 0; round < 400; round++) {
            Graph g = random(rnd, round % 2 == 1, 16);
            CoreReducer.Core core = CoreReducer.reduce(g.edges(), g.p(), g.directed(), g.s(), g.t());
            double value = core.edges().length == 0 ? 0.0
                    : TwoTerminal.enumerate(g.n(), core.edges(), g.directed(), g.s(), g.t(), core.q());
            assertEquals(exact(g), value, 1e-12, "round " + round);
            List<Integer> all = new ArrayList<>();
            for (int i = 0; i < g.edges().length; i++) {
                all.add(i);
            }
            assertEquals(new TwoTerminal(g.n(), g.edges(), g.directed()).reduce(all, g.s(), g.t()).size(),
                    core.edges().length, "round " + round + ": the same core size as TwoTerminal.reduce");
            if (core.edges().length < g.edges().length) {
                reduced++;
            }
        }
        assertTrue(reduced > 100, "most random graphs reduce: " + reduced);
    }

    @Test
    public void externalCountAgreesWithEnumeration() {
        assumeTrue(ExternalCounter.available(), "the external counter is not installed");
        Random rnd = new Random(42);
        for (int round = 0; round < 60; round++) {
            Graph g = random(rnd, round % 2 == 1, 14);
            OptionalDouble r = CoreReliability.external(g.edges(), g.directed(), g.s(), g.t(), g.p(), 30);
            assertTrue(r.isPresent(), "round " + round);
            assertEquals(exact(g), r.getAsDouble(), 1e-9, "round " + round);
        }
    }

    @Test
    public void factoringBracketsTheReliability() {
        Random rnd = new Random(42);
        for (int round = 0; round < 200; round++) {
            Graph g = random(rnd, round % 2 == 1, 20);
            double exact = exact(g);
            Estimate e = FactoringReliability.estimate(g.edges(), TwoTerminal.uniform(g.edges().length, !g.directed()),
                    g.p(), g.s(), g.t(), 8, 1000, 1_000_000L);
            assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-12, "round " + round + ": " + e
                    + " vs " + exact);
            assertTrue(e.hasValue(), "round " + round + ": " + e);
            assertTrue(Math.abs(e.value() - exact) <= Estimate.EPSILON + 1e-12, "round " + round);
            if (g.edges().length <= FactoringReliability.LEAF_EDGES) {
                assertEquals(Estimate.Method.EXACT, e.method(), "round " + round);
                assertEquals(exact, e.value(), 1e-12, "round " + round);
            }
            Estimate early = FactoringReliability.estimate(g.edges(),
                    TwoTerminal.uniform(g.edges().length, !g.directed()), g.p(), g.s(), g.t(), 1, 10, 3L);
            assertTrue(early.lower() <= exact + 1e-12 && exact <= early.upper() + 1e-12, "round " + round
                    + ", three leaves: " + early + " vs " + exact);
        }
    }

    @Test
    public void boundsHoldAndTightenWithMorePaths() {
        Random rnd = new Random(43);
        int lowerExact = 0;
        for (int round = 0; round < 400; round++) {
            Graph g = random(rnd, round % 2 == 1, 14);
            double exact = exact(g);
            BlockBounds bb = new BlockBounds(g.edges(), g.directed(), g.p());
            double lower = 0;
            for (int k : new int[] {1, 2, 4, 8, 16, 64}) {
                Estimate e = bb.bounds(g.s(), g.t(), k, 100_000);
                assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-9,
                        "round " + round + ", k " + k + ": " + e + " vs " + exact);
                assertTrue(e.lower() >= lower - 1e-12, "round " + round + ", k " + k + ": lower bound fell");
                lower = e.lower();
                if (k == 64 && Math.abs(e.lower() - exact) < 1e-12) {
                    lowerExact++;
                }
            }
        }
        assertTrue(lowerExact > 200, "with 64 paths the lower bound of most small graphs is exact: " + lowerExact);
    }

    @Test
    public void boundsOfAPathAndOfTwoDisjointPathsAreExact() {
        int[][] path = {{0, 2}, {2, 3}, {3, 1}};
        double[] p = {0.9, 0.8, 0.7};
        Estimate e = new BlockBounds(path, false, p).bounds(0, 1, 4, 1000);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(0.504, e.lower(), 1e-12);
        int[][] two = {{0, 2}, {2, 1}, {0, 3}, {3, 1}};
        double[] q = {0.9, 0.8, 0.7, 0.6};
        Estimate f = new BlockBounds(two, true, q).bounds(0, 1, 2, 1000);
        assertEquals(1 - (1 - 0.72) * (1 - 0.42), f.lower(), 1e-12);
        assertTrue(f.upper() >= f.lower());
    }

    /** A cycle of the given length, with the probabilities of the edges from a fixed seed. */
    static int[][] cycle(int length) {
        int[][] es = new int[length][];
        for (int i = 0; i < length; i++) {
            es[i] = new int[] {i, (i + 1) % length};
        }
        return es;
    }

    @Test
    public void estimatesCoverABlockAboveTheLimit() {
        int len = 250;
        int[][] es = cycle(len);
        double[] p = new double[len];
        Random rnd = new Random(44);
        for (int i = 0; i < len; i++) {
            p[i] = 0.97 + 0.03 * rnd.nextDouble();
        }
        TwoTerminal tt = new TwoTerminal(len, es, false);
        double one = 1;
        for (int i = 3; i < 100; i++) {
            one *= p[i];
        }
        double other = 1;
        for (int i = 100; i < len + 3; i++) {
            other *= p[i % len];
        }
        assertEquals(one + other - one * other, tt.reliabilityCached(3, 100, p), 1e-12);
        Estimate e = tt.reliabilityEstimate(3, 100, p);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(1 - (1 - one) * (1 - other), e.lower(), 1e-12);
        assertEquals(Estimate.Method.EXACT, tt.reliabilityEstimate(100, 3, p).method());
        assertEquals(1, tt.estimateProfile().get("cores_enumerated").longValue());
    }

    /** A grid of r x c vertices, numbered row by row, with a chain of the given length between two corners. */
    static int[][] gridWithChain(int r, int c, int chain) {
        List<int[]> es = new ArrayList<>();
        for (int i = 0; i < r; i++) {
            for (int j = 0; j < c; j++) {
                int v = i * c + j;
                if (j + 1 < c) {
                    es.add(new int[] {v, v + 1});
                }
                if (i + 1 < r) {
                    es.add(new int[] {v, v + c});
                }
            }
        }
        int prev = 0;
        for (int k = 0; k < chain - 1; k++) {
            es.add(new int[] {prev, r * c + k});
            prev = r * c + k;
        }
        es.add(new int[] {prev, r * c - 1});
        return es.toArray(new int[0][]);
    }

    @Test
    public void aLargeCoreGoesToTheCounterOrToBounds() {
        int[][] es = gridWithChain(3, 7, 180);
        int n = 21 + 179;
        Random rnd = new Random(45);
        double[] p = new double[es.length];
        for (int i = 0; i < p.length; i++) {
            p[i] = i < 32 ? 0.2 + 0.6 * rnd.nextDouble() : 0.999;
        }
        int s = 8;
        int t = 12;
        BlockBounds bb = new BlockBounds(es, false, p);
        Estimate bounds = bb.bounds(s, t, 8, 10_000);
        assertEquals(Estimate.Method.BOUNDS, bounds.method());
        String old = System.getProperty("probmat.counter");
        System.setProperty("probmat.counter", "none");
        try {
            TwoTerminal off = new TwoTerminal(n, es, false);
            assertThrows(NotComputed.class, () -> off.reliabilityCached(s, t, p));
            Estimate e = off.reliabilityEstimate(s, t, p);
            assertTrue(e.hasValue(), e.toString());
            assertEquals(1, off.estimateProfile().get("cores_factored").longValue());
            assertTrue(Math.max(bounds.lower(), e.lower()) <= Math.min(bounds.upper(), e.upper()) + 1e-12,
                    bounds + " vs " + e);
        } finally {
            if (old == null) {
                System.clearProperty("probmat.counter");
            } else {
                System.setProperty("probmat.counter", old);
            }
        }
        assumeTrue(ExternalCounter.available(), "the external counter is not installed");
        TwoTerminal on = new TwoTerminal(n, es, false);
        Estimate e = on.reliabilityEstimate(s, t, p);
        assertEquals(Estimate.Method.EXTERNAL, e.method());
        assertTrue(bounds.lower() <= e.lower() + 1e-12 && e.lower() <= bounds.upper() + 1e-9, bounds + " vs " + e);
    }

    @Test
    public void preparedEstimatesEqualTheLazyOnes() {
        int[][] es = gridWithChain(2, 3, 196);
        int n = 6 + 195;
        Random rnd = new Random(46);
        double[] p = new double[es.length];
        for (int i = 0; i < p.length; i++) {
            p[i] = i < 7 ? 0.2 + 0.6 * rnd.nextDouble() : 0.99 + 0.01 * rnd.nextDouble();
        }
        TwoTerminal lazy = new TwoTerminal(n, es, false);
        TwoTerminal prepared = new TwoTerminal(n, es, false);
        prepared.prepareEstimates(p);
        assertEquals(n * (n - 1) / 2, prepared.estimateProfile().get("cores_enumerated").longValue());
        for (int s = 0; s < n; s += 7) {
            for (int t = 0; t < n; t += 5) {
                if (s != t) {
                    Estimate a = lazy.reliabilityEstimate(s, t, p);
                    Estimate b = prepared.reliabilityEstimate(s, t, p);
                    assertEquals(a, b, s + " to " + t);
                    assertEquals(Estimate.Method.EXACT, a.method());
                    assertEquals(TwoTerminal.enumerate(n, reduceForTest(es, p, s, t), false, s, t,
                            CoreReducer.reduce(es, p, false, s, t).q()), a.lower(), 1e-12);
                }
            }
        }
    }

    private static int[][] reduceForTest(int[][] es, double[] p, int s, int t) {
        return CoreReducer.reduce(es, p, false, s, t).edges();
    }

    static double exact(TestTwoTerminal.Mixed g, int s, int t) {
        return TwoTerminal.enumerate(g.n(), g.edges(), g.undirected(), s, t, g.p());
    }

    @Test
    public void mixedReducerKeepsTheReliability() {
        Random rnd = new Random(51);
        int reduced = 0;
        int oriented = 0;
        for (int round = 0; round < 600; round++) {
            TestTwoTerminal.Mixed g = TestTwoTerminal.randomMixed(rnd, 16, 0.05);
            if (g.edges().length > 0 && rnd.nextDouble() < 0.2) {
                g.p()[rnd.nextInt(g.edges().length)] = 1.0;
            }
            int s = rnd.nextInt(g.n());
            int t = (s + 1 + rnd.nextInt(g.n() - 1)) % g.n();
            CoreReducer.Core core = CoreReducer.reduce(g.edges(), g.p(), g.undirected(), s, t);
            double value = core.edges().length == 0 ? 0.0
                    : TwoTerminal.enumerate(g.n(), core.edges(), core.undirected(), s, t, core.q());
            assertEquals(exact(g, s, t), value, 1e-12, "round " + round);
            List<Integer> all = new ArrayList<>();
            for (int i = 0; i < g.edges().length; i++) {
                all.add(i);
            }
            List<TwoTerminal.Edge> byLabels = new TwoTerminal(g.n(), g.edges(), g.undirected()).reduce(all, s, t);
            assertEquals(byLabels.size(), core.edges().length,
                    "round " + round + ": the same core size as TwoTerminal.reduce");
            long undirectedLeft = 0;
            for (boolean u : core.undirected()) {
                undirectedLeft += u ? 1 : 0;
            }
            assertEquals(byLabels.stream().filter(TwoTerminal.Edge::undirected).count(), undirectedLeft,
                    "round " + round + ": as many undirected edges as TwoTerminal.reduce");
            long undirectedBefore = 0;
            for (boolean u : g.undirected()) {
                undirectedBefore += u ? 1 : 0;
            }
            if (core.edges().length < g.edges().length) {
                reduced++;
            }
            if (undirectedLeft < undirectedBefore && core.edges().length > 0) {
                oriented++;
            }
        }
        assertTrue(reduced > 200, "most random graphs reduce: " + reduced);
        assertTrue(oriented > 50, "undirected edges become directed: " + oriented);
    }

    @Test
    public void mixedExternalCountAgreesWithEnumeration() {
        assumeTrue(ExternalCounter.available(), "the external counter is not installed");
        Random rnd = new Random(52);
        for (int round = 0; round < 60; round++) {
            TestTwoTerminal.Mixed g = TestTwoTerminal.randomMixed(rnd, 14, 0.05);
            int s = rnd.nextInt(g.n());
            int t = (s + 1 + rnd.nextInt(g.n() - 1)) % g.n();
            OptionalDouble r = CoreReliability.external(g.edges(), g.undirected(), s, t, g.p(), 30);
            assertTrue(r.isPresent(), "round " + round);
            assertEquals(exact(g, s, t), r.getAsDouble(), 1e-9, "round " + round);
        }
    }

    @Test
    public void mixedFactoringBracketsTheReliability() {
        Random rnd = new Random(52);
        for (int round = 0; round < 200; round++) {
            TestTwoTerminal.Mixed g = TestTwoTerminal.randomMixed(rnd, 20, 0.05);
            int s = rnd.nextInt(g.n());
            int t = (s + 1 + rnd.nextInt(g.n() - 1)) % g.n();
            double exact = exact(g, s, t);
            Estimate e = FactoringReliability.estimate(g.edges(), g.undirected(), g.p(), s, t, 8, 1000, 1_000_000L);
            assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-12, "round " + round + ": " + e
                    + " vs " + exact);
            assertTrue(e.hasValue(), "round " + round + ": " + e);
            if (g.edges().length <= FactoringReliability.LEAF_EDGES) {
                assertEquals(exact, e.value(), 1e-12, "round " + round);
            }
        }
    }

    @Test
    public void mixedBoundsHoldAndTightenWithMorePaths() {
        Random rnd = new Random(53);
        int lowerExact = 0;
        int bounded = 0;
        for (int round = 0; round < 500; round++) {
            TestTwoTerminal.Mixed g = TestTwoTerminal.randomMixed(rnd, 14, 0.05);
            if (g.edges().length > 0 && rnd.nextDouble() < 0.2) {
                g.p()[rnd.nextInt(g.edges().length)] = 1.0;
            }
            int s = rnd.nextInt(g.n());
            int t = (s + 1 + rnd.nextInt(g.n() - 1)) % g.n();
            double exact = exact(g, s, t);
            BlockBounds bb = new BlockBounds(g.edges(), g.undirected(), g.p());
            double lower = 0;
            for (int k : new int[] {1, 2, 4, 8, 16, 64}) {
                Estimate e = bb.bounds(s, t, k, 100_000);
                assertTrue(e.lower() <= exact + 1e-12 && exact <= e.upper() + 1e-9,
                        "round " + round + ", k " + k + ": " + e + " vs " + exact);
                assertTrue(e.lower() >= lower - 1e-12, "round " + round + ", k " + k + ": lower bound fell");
                lower = e.lower();
                if (k == 1 && e.method() == Estimate.Method.BOUNDS) {
                    bounded++;
                }
                if (k == 64 && Math.abs(e.lower() - exact) < 1e-12) {
                    lowerExact++;
                }
            }
            Estimate small = bb.bounds(s, t, 2, 3);
            assertTrue(small.lower() <= exact + 1e-12 && exact <= small.upper() + 1e-9,
                    "round " + round + " with a budget of 3: " + small + " vs " + exact);
        }
        assertTrue(bounded > 200, "most pairs need bounds with one path: " + bounded);
        assertTrue(lowerExact > 250, "with 64 paths the lower bound of most small graphs is exact: " + lowerExact);
    }

    @Test
    public void aMixedPathHasExactBounds() {
        int[][] path = {{0, 2}, {3, 2}, {3, 1}};
        double[] p = {0.9, 0.8, 0.7};
        Estimate e = new BlockBounds(path, new boolean[] {false, true, false}, p).bounds(0, 1, 4, 1000);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(0.504, e.lower(), 1e-12);
        Estimate back = new BlockBounds(path, new boolean[] {false, true, false}, p).bounds(1, 0, 4, 1000);
        assertEquals(0.0, back.upper());
    }

    /**
     * A mixed grid with a long chain: a block above the limit whose core goes to the counter or to bounds, which
     * contain the value of the counter.
     */
    @Test
    public void aLargeMixedCoreGoesToTheCounterOrToBounds() {
        int[][] es = gridWithChain(3, 7, 180);
        int n = 21 + 179;
        Random rnd = new Random(54);
        double[] p = new double[es.length];
        boolean[] und = new boolean[es.length];
        for (int i = 0; i < p.length; i++) {
            p[i] = i < 32 ? 0.2 + 0.6 * rnd.nextDouble() : 0.999;
            und[i] = i >= 32 || rnd.nextDouble() < 0.6;
        }
        int s = 8;
        int t = 12;
        Estimate bounds = new BlockBounds(es, und, p).bounds(s, t, 8, 10_000);
        assertEquals(Estimate.Method.BOUNDS, bounds.method());
        String old = System.getProperty("probmat.counter");
        System.setProperty("probmat.counter", "none");
        try {
            TwoTerminal off = new TwoTerminal(n, es, und);
            assertTrue(off.mixed());
            assertThrows(NotComputed.class, () -> off.reliabilityCached(s, t, p));
            Estimate e = off.reliabilityEstimate(s, t, p);
            assertTrue(e.hasValue(), e.toString());
            assertEquals(1, off.estimateProfile().get("cores_factored").longValue());
            assertTrue(Math.max(bounds.lower(), e.lower()) <= Math.min(bounds.upper(), e.upper()) + 1e-12,
                    bounds + " vs " + e);
        } finally {
            if (old == null) {
                System.clearProperty("probmat.counter");
            } else {
                System.setProperty("probmat.counter", old);
            }
        }
        assumeTrue(ExternalCounter.available(), "the external counter is not installed");
        TwoTerminal on = new TwoTerminal(n, es, und);
        Estimate e = on.reliabilityEstimate(s, t, p);
        assertEquals(Estimate.Method.EXTERNAL, e.method());
        assertTrue(bounds.lower() <= e.lower() + 1e-12 && e.lower() <= bounds.upper() + 1e-9, bounds + " vs " + e);
    }
}
