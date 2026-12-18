package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;

public class TestTwoTerminal {

    @Test
    public void largeDirectedBlockUsesTheSameCoreAsFullReduction() {
        // A wide block with one reversed edge gives both direct paths and a shared detour.
        int[][] edges = new int[240][2];
        double[] p = new double[240];
        for (int i = 0; i < 120; i++) {
            edges[2 * i] = new int[] {i, 120};
            edges[2 * i + 1] = new int[] {i, 121};
            p[2 * i] = 0.1 + i * 0.003;
            p[2 * i + 1] = 0.25;
        }
        edges[1] = new int[] {121, 0};
        var graph = new TwoTerminal(122, edges, true);
        assertEquals(240, graph.largestBlockOnPath(1, 120));
        for (int s : new int[] {0, 1, 17, 119, 120, 121}) {
            for (int t : new int[] {0, 1, 120, 121}) if (s != t) {
                var core = CoreReducer.reduce(edges, p, true, s, t);
                double expected = TwoTerminal.enumerate(122, core.edges(), core.undirected(), s, t, core.q());
                assertEquals(expected, graph.reliabilityCached(s, t, p), 1e-12);
                assertEquals(expected, graph.reliabilityEstimate(s, t, p).lower(), 1e-12);
            }
        }
    }

    @Test
    public void rootedForestPreservesDirectionAndDisconnectedComponents() {
        int[][] edges = {{0, 1}, {1, 2}, {2, 3}, {3, 1}, {2, 4}, {1, 5}, {6, 7}};
        double[] p = {0.4, 0.3, 0.1, 0.2, 0.5, 0.8, 0.7};
        var graph = new TwoTerminal(9, edges, true);
        for (int s = 0; s < 9; s++) for (int t = 0; t < 9; t++) if (s != t) {
            double exact = TwoTerminal.enumerate(9, edges, true, s, t, p);
            assertEquals(exact, graph.reliabilityCached(s, t, p), 1e-12);
            assertEquals(exact, graph.reliabilityEstimate(s, t, p).lower(), 1e-12);
        }
        assertEquals(3, graph.largestBlockOnPath(0, 4));
        assertEquals(1, graph.largestBlockOnPath(5, 0));
        assertEquals(0, graph.largestBlockOnPath(4, 7));
    }

    @Test
    public void pathEdgesPreserveReachabilityInEveryWorld() {
        int[][] edges = {{0, 1}, {1, 2}, {2, 3}, {3, 1}, {2, 4}, {4, 5}, {5, 2}, {4, 4}};
        var structure = new TwoTerminal(7, edges, false);
        assertEquals(java.util.BitSet.valueOf(new long[] {15}), structure.edgesOnPath(0, 3));
        for (int s = 0; s < 7; s++) for (int t = 0; t < 7; t++) if (s != t) {
            var selected = structure.edgesOnPath(s, t);
            int mask = selected.isEmpty() ? 0 : (int) selected.toLongArray()[0];
            for (int world = 0; world < 256; world++) {
                assertEquals(reaches(edges, world, s, t), reaches(edges, world & mask, s, t),
                        "world " + world + ", terminals " + s + ", " + t);
            }
        }
    }

    private static boolean reaches(int[][] edges, int world, int s, int t) {
        int reached = 1 << s, previous;
        do {
            previous = reached;
            for (int i = 0; i < edges.length; i++) if ((world & (1 << i)) != 0) {
                int ends = (1 << edges[i][0]) | (1 << edges[i][1]);
                if ((reached & ends) != 0) reached |= ends;
            }
        } while (reached != previous);
        return (reached & (1 << t)) != 0;
    }

    @Test
    public void certainReachabilityStaysWithinTheProbabilityRange() {
        int[][] edges = {{0, 1}, {2, 3}, {3, 4}};
        double[] p = {1.0, 0.1, 0.4};
        assertEquals(1.0, TwoTerminal.enumerate(5, edges, true, 0, 1, p));
    }

    static double[] probabilities(Random rnd, int m) {
        double[] p = new double[m];
        for (int i = 0; i < m; i++) {
            p[i] = 0.1 + 0.8 * rnd.nextDouble();
        }
        return p;
    }

    /** Every original edge appears at most once over all cores, so the core edges are independent. */
    static void assertEdgesUsedOnce(List<TwoTerminal.Block> blocks) {
        List<Integer> used = new ArrayList<>();
        for (TwoTerminal.Block b : blocks) {
            for (TwoTerminal.Edge e : b.core()) {
                e.label().edges(used);
            }
        }
        assertEquals(used.size(), new HashSet<>(used).size(), used.toString());
    }

    @Test
    public void wheatstoneBridgeKeepsFiveEdges() {
        int[][] edges = {{0, 1}, {0, 2}, {1, 2}, {1, 3}, {2, 3}};
        double[] p = {0.9, 0.8, 0.7, 0.6, 0.5};
        TwoTerminal tt = new TwoTerminal(4, edges, false);
        List<TwoTerminal.Block> blocks = tt.decompose(0, 3);
        assertEquals(1, blocks.size());
        assertEquals(5, blocks.get(0).core().size());
        assertEquals(TwoTerminal.enumerate(4, edges, false, 0, 3, p), tt.reliability(0, 3, p), 1e-12);
    }

    @Test
    public void seriesParallelGraphReducesToOneEdge() {
        int[][] edges = {{0, 1}, {1, 3}, {0, 3}, {0, 2}, {2, 4}, {4, 3}, {2, 4}};
        double[] p = {0.9, 0.8, 0.3, 0.6, 0.5, 0.7, 0.4};
        TwoTerminal tt = new TwoTerminal(5, edges, false);
        List<TwoTerminal.Block> blocks = tt.decompose(0, 3);
        assertEquals(1, blocks.size());
        assertEquals(1, blocks.get(0).core().size());
        TwoTerminal.Edge e = blocks.get(0).core().get(0);
        assertEquals(Set.of(0, 3), Set.of(e.u(), e.v()));
        assertEquals(TwoTerminal.enumerate(5, edges, false, 0, 3, p), e.label().probability(p), 1e-12);
        assertEdgesUsedOnce(blocks);
    }

    @Test
    public void cutVerticesSplitThePathIntoBlocks() {
        int[][] edges = {{0, 1}, {1, 2}, {2, 3}, {3, 1}, {3, 4}, {2, 5}};
        double[] p = {0.9, 0.8, 0.7, 0.6, 0.5, 0.4};
        TwoTerminal tt = new TwoTerminal(6, edges, false);
        List<TwoTerminal.Block> blocks = tt.decompose(0, 4);
        assertEquals(3, blocks.size());
        assertEquals(List.of(0, 1, 3), blocks.stream().map(TwoTerminal.Block::entry).toList());
        assertEquals(List.of(1, 3, 4), blocks.stream().map(TwoTerminal.Block::exit).toList());
        for (TwoTerminal.Block b : blocks) {
            assertEquals(1, b.core().size());
        }
        assertEquals(TwoTerminal.enumerate(6, edges, false, 0, 4, p), tt.reliability(0, 4, p), 1e-12);
        assertEquals(0.0, new TwoTerminal(7, edges, false).reliability(0, 6, p));
    }

    @Test
    public void randomGraphsAgreeWithEnumeration() {
        Random rnd = new Random(26);
        int cores = 0;
        for (int round = 0; round < 300; round++) {
            boolean directed = round % 2 == 1;
            int n = 4 + rnd.nextInt(4);
            List<int[]> list = new ArrayList<>();
            for (int u = 0; u < n; u++) {
                for (int v = 0; v < n; v++) {
                    if (u != v && (directed || u < v) && rnd.nextDouble() < 0.45 && list.size() < 16) {
                        list.add(new int[] {u, v});
                    }
                }
            }
            if (rnd.nextDouble() < 0.3 && !list.isEmpty()) {
                list.add(list.get(rnd.nextInt(list.size())).clone());
            }
            int[][] edges = list.toArray(new int[0][]);
            double[] p = probabilities(rnd, edges.length);
            int s = rnd.nextInt(n);
            int t = (s + 1 + rnd.nextInt(n - 1)) % n;
            TwoTerminal tt = new TwoTerminal(n, edges, directed);
            double expected = TwoTerminal.enumerate(n, edges, directed, s, t, p);
            assertEquals(expected, tt.reliability(s, t, p), 1e-12, "round " + round);
            List<TwoTerminal.Block> blocks = tt.decompose(s, t);
            assertEdgesUsedOnce(blocks);
            if (blocks.stream().anyMatch(b -> b.core().size() > 1)) {
                cores++;
            }
        }
        assertTrue(cores > 0, "some random graphs keep a core of several edges");
    }

    /** Pr(a cycle through x) in a directed graph, or Pr(an edge at x) in an undirected one, by enumeration. */
    static double selfByEnumeration(int n, int[][] es, boolean directed, int x, double[] p) {
        double total = 0;
        for (long mask = 0; mask < (1L << es.length); mask++) {
            double w = 1;
            for (int i = 0; i < es.length; i++) {
                w *= ((mask >>> i) & 1) != 0 ? p[i] : 1 - p[i];
            }
            boolean holds = false;
            if (!directed) {
                for (int i = 0; i < es.length; i++) {
                    holds |= ((mask >>> i) & 1) != 0 && (es[i][0] == x || es[i][1] == x);
                }
            } else {
                boolean[] seen = new boolean[n];
                java.util.ArrayDeque<Integer> queue = new java.util.ArrayDeque<>();
                for (int i = 0; i < es.length; i++) {
                    if (((mask >>> i) & 1) != 0 && es[i][0] == x && !seen[es[i][1]]) {
                        seen[es[i][1]] = true;
                        queue.add(es[i][1]);
                    }
                }
                while (!queue.isEmpty()) {
                    int u = queue.poll();
                    for (int i = 0; i < es.length; i++) {
                        if (((mask >>> i) & 1) != 0 && es[i][0] == u && !seen[es[i][1]]) {
                            seen[es[i][1]] = true;
                            queue.add(es[i][1]);
                        }
                    }
                }
                holds = seen[x];
            }
            if (holds) {
                total += w;
            }
        }
        return total;
    }

    @Test
    public void closurePairOfAVertexWithItself() {
        Random rnd = new Random(31);
        for (int round = 0; round < 200; round++) {
            boolean directed = round % 2 == 0;
            int n = 3 + rnd.nextInt(4);
            List<int[]> list = new ArrayList<>();
            for (int u = 0; u < n; u++) {
                for (int v = 0; v < n; v++) {
                    if ((directed || u <= v) && rnd.nextDouble() < (u == v ? 0.1 : 0.4) && list.size() < 14) {
                        list.add(new int[] {u, v});
                    }
                }
            }
            int[][] edges = list.toArray(new int[0][]);
            double[] p = probabilities(rnd, edges.length);
            int x = rnd.nextInt(n);
            assertEquals(selfByEnumeration(n, edges, directed, x, p),
                new TwoTerminal(n, edges, directed).selfReliability(x, p), 1e-12, "round " + round);
        }
    }

    /** A random mixed graph: directed and undirected edges, antiparallel arcs, and parallel edges of both kinds. */
    record Mixed(int n, int[][] edges, boolean[] undirected, double[] p) {}

    static Mixed randomMixed(Random rnd, int maxEdges, double selfLoops) {
        int n = 4 + rnd.nextInt(4);
        List<int[]> list = new ArrayList<>();
        List<Boolean> und = new ArrayList<>();
        for (int u = 0; u < n; u++) {
            for (int v = 0; v < n; v++) {
                if (list.size() >= maxEdges || rnd.nextDouble() >= (u == v ? selfLoops : 0.45)) {
                    continue;
                }
                boolean undirected = u != v && rnd.nextBoolean();
                if (undirected && u > v) {
                    continue;
                }
                list.add(new int[] {u, v});
                und.add(undirected);
            }
        }
        if (rnd.nextDouble() < 0.4 && !list.isEmpty() && list.size() < maxEdges + 2) {
            int i = rnd.nextInt(list.size());
            list.add(list.get(i).clone());
            und.add(rnd.nextBoolean() ? und.get(i) : !und.get(i));
        }
        boolean[] flags = new boolean[und.size()];
        for (int i = 0; i < flags.length; i++) {
            flags[i] = und.get(i);
        }
        return new Mixed(n, list.toArray(new int[0][]), flags, probabilities(rnd, list.size()));
    }

    @Test
    public void mixedGraphsAgreeWithEnumeration() {
        Random rnd = new Random(27);
        int cores = 0;
        int mixedGraphs = 0;
        for (int round = 0; round < 400; round++) {
            Mixed g = randomMixed(rnd, 15, 0.0);
            int s = rnd.nextInt(g.n());
            int t = (s + 1 + rnd.nextInt(g.n() - 1)) % g.n();
            TwoTerminal tt = new TwoTerminal(g.n(), g.edges(), g.undirected());
            mixedGraphs += tt.mixed() ? 1 : 0;
            double expected = TwoTerminal.enumerate(g.n(), g.edges(), g.undirected(), s, t, g.p());
            assertEquals(expected, tt.reliability(s, t, g.p()), 1e-12, "round " + round);
            assertEquals(expected, tt.reliabilityCached(s, t, g.p()), 1e-12, "round " + round);
            Estimate e = tt.reliabilityEstimate(s, t, g.p());
            assertTrue(e.isExact(), "round " + round);
            assertEquals(expected, e.lower(), 1e-12, "round " + round);
            List<TwoTerminal.Block> blocks = tt.decompose(s, t);
            assertEdgesUsedOnce(blocks);
            if (blocks.stream().anyMatch(b -> b.core().size() > 1)) {
                cores++;
            }
        }
        assertTrue(mixedGraphs > 300, "most random graphs are mixed: " + mixedGraphs);
        assertTrue(cores > 0, "some random graphs keep a core of several edges");
    }

    /** An undirected edge is one variable that paths use in either direction; a directed edge is usable one way. */
    @Test
    public void anUndirectedEdgeIsOneVariableForBothDirections() {
        int[][] edges = {{0, 1}, {1, 2}, {2, 1}};
        double[] p = {0.5, 0.4, 0.3};
        TwoTerminal mixed = new TwoTerminal(3, edges, new boolean[] {true, false, false});
        assertEquals(0.5 * 0.4, mixed.reliability(0, 2, p), 1e-15);
        assertEquals(0.3 * 0.5, mixed.reliability(2, 0, p), 1e-15);
        int[][] path = {{0, 1}, {2, 1}};
        TwoTerminal u = new TwoTerminal(3, path, new boolean[] {true, false});
        assertEquals(0.0, u.reliability(0, 2, new double[] {0.5, 0.4}));
        assertEquals(0.2, u.reliability(2, 0, new double[] {0.5, 0.4}), 1e-15);
        assertEquals(0.5, u.selfReliability(0, new double[] {0.5, 0.4}), 1e-15);
        assertEquals(0.5, u.selfReliability(1, new double[] {0.5, 0.4}), 1e-15);
        assertEquals(0.0, u.selfReliability(2, new double[] {0.5, 0.4}));
    }

    /** Pr(x reaches x by a walk of at least one edge) in a mixed graph, by enumeration. */
    static double mixedSelfByEnumeration(int n, int[][] es, boolean[] und, int x, double[] p) {
        double total = 0;
        for (long mask = 0; mask < (1L << es.length); mask++) {
            double w = 1;
            for (int i = 0; i < es.length; i++) {
                w *= ((mask >>> i) & 1) != 0 ? p[i] : 1 - p[i];
            }
            boolean[] seen = new boolean[n];
            java.util.ArrayDeque<Integer> queue = new java.util.ArrayDeque<>();
            queue.add(x);
            while (!queue.isEmpty()) {
                int u = queue.poll();
                for (int i = 0; i < es.length; i++) {
                    if (((mask >>> i) & 1) == 0) {
                        continue;
                    }
                    int v = es[i][0] == u ? es[i][1] : und[i] && es[i][1] == u ? es[i][0] : -1;
                    if (v >= 0 && !seen[v]) {
                        seen[v] = true;
                        queue.add(v);
                    }
                }
            }
            if (seen[x]) {
                total += w;
            }
        }
        return total;
    }

    @Test
    public void mixedClosurePairOfAVertexWithItself() {
        Random rnd = new Random(32);
        for (int round = 0; round < 300; round++) {
            Mixed g = randomMixed(rnd, 13, 0.1);
            int x = rnd.nextInt(g.n());
            double expected = mixedSelfByEnumeration(g.n(), g.edges(), g.undirected(), x, g.p());
            TwoTerminal tt = new TwoTerminal(g.n(), g.edges(), g.undirected());
            assertEquals(expected, tt.selfReliability(x, g.p()), 1e-12, "round " + round);
            assertEquals(expected, tt.selfReliabilityCached(x, g.p()), 1e-12, "round " + round);
            Estimate e = tt.selfReliabilityEstimate(x, g.p());
            assertTrue(e.isExact(), "round " + round);
            assertEquals(expected, e.lower(), 1e-12, "round " + round);
        }
    }

    /**
     * A large mixed cycle reduces to two ways around it; reversing the terminals changes reachability.
     */
    @Test
    public void aMixedBlockAboveTheLimitHasExactEstimatesInBothDirections() {
        int len = 250;
        int[][] es = new int[len][];
        boolean[] und = new boolean[len];
        double[] p = new double[len];
        Random rnd = new Random(47);
        for (int i = 0; i < len; i++) {
            es[i] = new int[] {i, (i + 1) % len};
            und[i] = i < 100 || i >= 150 || i % 7 != 0;
            p[i] = 0.97 + 0.03 * rnd.nextDouble();
        }
        TwoTerminal tt = new TwoTerminal(len, es, und);
        double forward = 1;
        for (int i = 3; i < 200; i++) {
            forward *= p[i];
        }
        double around = 1;
        for (int i = 200; i < len + 3; i++) {
            around *= p[i % len];
        }
        assertEquals(1 - (1 - forward) * (1 - around), tt.reliabilityCached(3, 200, p), 1e-12);
        assertEquals(around, tt.reliabilityCached(200, 3, p), 1e-12);
        Estimate e = tt.reliabilityEstimate(3, 200, p);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(1 - (1 - forward) * (1 - around), e.lower(), 1e-12);
        Estimate back = tt.reliabilityEstimate(200, 3, p);
        assertEquals(Estimate.Method.EXACT, back.method());
        assertEquals(around, back.lower(), 1e-12, "the directed edges between 100 and 150 block the way back");
    }

    @Test
    public void largeUndirectedCycleUsesExactReductionAndBothDirections() {
        int n = 600;
        int[][] edges = new int[n][];
        double[] p = new double[n];
        for (int i = 0; i < n; i++) {
            edges[i] = new int[] {i, (i + 1) % n};
            p[i] = 0.99;
        }
        var graph = new TwoTerminal(n, edges, false);
        double left = Math.pow(.99, 200), right = Math.pow(.99, 400);
        double expected = left + right - left * right;
        assertEquals(expected, graph.reliabilityCached(0, 200, p), 1e-12);
        assertEquals(expected, graph.reliabilityCached(200, 0, p), 1e-12);
        double[] changed = p.clone();
        java.util.Arrays.fill(changed, 1);
        assertEquals(1.0, graph.reliabilityCached(0, 200, changed));
        assertEquals(1.0, graph.reliabilityCached(200, 0, changed));
    }

    @Test
    public void irreducibleLargeBlockKeepsTheExactLimit() {
        List<int[]> edges = new ArrayList<>();
        for (int u = 0; u < 22; u++) for (int v = u + 1; v < 22; v++) edges.add(new int[] {u, v});
        double[] p = new double[edges.size()];
        java.util.Arrays.fill(p, .5);
        var graph = new TwoTerminal(22, edges.toArray(int[][]::new), false);
        assertThrows(NotComputed.class, () -> graph.reliabilityCached(0, 1, p));
        assertThrows(NotComputed.class, () -> graph.reliabilityCached(1, 0, p));
    }

    /**
     * Probabilities of 1/4, 1/2 and 3/4: with at most 16 edges every product, union and sum of worlds below has a
     * denominator of at most 2^32, so it is exact in a double, and a difference from the enumeration is an error of the
     * reduction, however small the worlds it misses.
     */
    static double[] dyadic(Random rnd, int m) {
        double[] p = new double[m];
        for (int i = 0; i < m; i++) {
            p[i] = (1 + rnd.nextInt(3)) / 4.0;
        }
        return p;
    }

    @Test
    public void mixedGraphsWithDyadicProbabilitiesAreExact() {
        Random rnd = new Random(28);
        for (int round = 0; round < 500; round++) {
            Mixed g0 = randomMixed(rnd, 15, 0.1);
            Mixed g = new Mixed(g0.n(), g0.edges(), g0.undirected(), dyadic(rnd, g0.edges().length));
            int s = rnd.nextInt(g.n());
            int t = (s + 1 + rnd.nextInt(g.n() - 1)) % g.n();
            TwoTerminal tt = new TwoTerminal(g.n(), g.edges(), g.undirected());
            double expected = TwoTerminal.enumerate(g.n(), g.edges(), g.undirected(), s, t, g.p());
            assertEquals(expected, tt.reliability(s, t, g.p()), 0.0, "round " + round);
            assertEquals(expected, tt.reliabilityCached(s, t, g.p()), 0.0, "round " + round);
            assertEquals(expected, tt.reliabilityEstimate(s, t, g.p()).lower(), 0.0, "round " + round);
            CoreReducer.Core core = CoreReducer.reduce(g.edges(), g.p(), g.undirected(), s, t);
            assertEquals(expected, core.edges().length == 0 ? 0.0
                    : TwoTerminal.enumerate(g.n(), core.edges(), core.undirected(), s, t, core.q()), 0.0,
                    "round " + round + ": the worklist reduction");
            double self = mixedSelfByEnumeration(g.n(), g.edges(), g.undirected(), s, g.p());
            assertEquals(self, tt.selfReliability(s, g.p()), 0.0, "round " + round + ": (s, s)");
            assertEquals(self, tt.selfReliabilityEstimate(s, g.p()).lower(), 0.0, "round " + round + ": (s, s)");
        }
    }

    /** Pr(t reachable from s) by enumeration with a plain breadth-first search, independent of TwoTerminal. */
    static double reachByEnumeration(int n, int[][] es, boolean[] und, int s, int t, double[] p) {
        double total = 0;
        for (long mask = 0; mask < (1L << es.length); mask++) {
            double w = 1;
            for (int i = 0; i < es.length; i++) {
                w *= ((mask >>> i) & 1) != 0 ? p[i] : 1 - p[i];
            }
            boolean[] seen = new boolean[n];
            seen[s] = true;
            java.util.ArrayDeque<Integer> queue = new java.util.ArrayDeque<>(List.of(s));
            while (!queue.isEmpty()) {
                int u = queue.poll();
                for (int i = 0; i < es.length; i++) {
                    if (((mask >>> i) & 1) == 0) {
                        continue;
                    }
                    int v = es[i][0] == u ? es[i][1] : und[i] && es[i][1] == u ? es[i][0] : -1;
                    if (v >= 0 && !seen[v]) {
                        seen[v] = true;
                        queue.add(v);
                    }
                }
            }
            if (seen[t]) {
                total += w;
            }
        }
        return total;
    }

    /** The enumeration of the store against a plain search, with self-loops, s = t and terminals without edges. */
    @Test
    public void enumerationAgreesWithAPlainSearch() {
        Random rnd = new Random(29);
        for (int round = 0; round < 300; round++) {
            Mixed g = randomMixed(rnd, 14, 0.15);
            int s = rnd.nextInt(g.n() + 1);
            int t = rnd.nextInt(g.n() + 1);
            int n = g.n() + 1;
            double expected = reachByEnumeration(n, g.edges(), g.undirected(), s, t, g.p());
            assertEquals(expected, TwoTerminal.enumerate(n, g.edges(), g.undirected(), s, t, g.p()), 1e-12,
                    "round " + round);
            boolean[] all = new boolean[g.edges().length];
            java.util.Arrays.fill(all, round % 2 == 0);
            assertEquals(reachByEnumeration(n, g.edges(), all, s, t, g.p()),
                    TwoTerminal.enumerate(n, g.edges(), round % 2 == 1, s, t, g.p()), 1e-12, "round " + round);
        }
    }
}
