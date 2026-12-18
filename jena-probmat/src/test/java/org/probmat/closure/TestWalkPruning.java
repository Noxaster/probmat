package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.probmat.prob.Estimate;
import org.probmat.prob.Probability;

/**
 * The edges a block keeps before its reduction (CoreReducer.onWalks): only those on walks from the entry to the
 * exit, with the reliability unchanged; and the cores of a directed block that each get their own try of the external
 * counter.
 */
public class TestWalkPruning {

    @TempDir
    Path temporary;

    private static boolean[] directed(int m) {
        return new boolean[m];
    }

    private static double[] constant(int m, double p) {
        double[] q = new double[m];
        Arrays.fill(q, p);
        return q;
    }

    /**
     * Two paths from 0 to 3 through 1 and 2. Vertices 4 and 5 form a cycle that 1 and 2 enter but that never leads to
     * 3; vertices 6 and 7 form a cycle that leads to 1 and 2 but that 0 never reaches. Undirected, all eight vertices
     * lie in one block, and every vertex but the terminals has a way in and a way out, so the rules of the reduction
     * alone remove nothing.
     */
    private static final int[][] OFF_THE_WALK = {
        {0, 1}, {1, 3}, {0, 2}, {2, 3},
        {1, 4}, {4, 5}, {5, 4}, {2, 5},
        {7, 6}, {6, 7}, {6, 1}, {7, 2}};

    @Test
    public void aCycleOffTheWalkIsPruned() {
        int[][] es = OFF_THE_WALK;
        double[] p = {0.9, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2, 0.35, 0.45, 0.55, 0.65};
        assertArrayEquals(new int[] {0, 1, 2, 3}, CoreReducer.onWalks(es, directed(es.length), 0, 3));
        TwoTerminal tt = new TwoTerminal(8, es, true);
        assertEquals(1, tt.biconnectedComponents().size(), "one block");
        double expected = Probability.union(0.9 * 0.8, 0.7 * 0.6);
        assertEquals(expected, TwoTerminal.enumerate(8, es, true, 0, 3, p), 1e-12);

        CoreReducer.Core core = CoreReducer.reduce(es, p, true, 0, 3);
        assertEquals(1, core.edges().length);
        assertArrayEquals(new int[] {0, 3}, core.edges()[0]);
        assertEquals(expected, core.q()[0], 1e-12);

        List<TwoTerminal.Block> blocks = tt.decompose(0, 3);
        assertEquals(1, blocks.size());
        assertEquals(1, blocks.get(0).core().size());
        assertEquals(expected, tt.reliability(0, 3, p), 1e-12);
        assertEquals(expected, tt.reliabilityCached(0, 3, p), 1e-12);
        Estimate e = tt.reliabilityEstimate(0, 3, p);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(expected, e.lower(), 1e-12);
    }

    /**
     * The same graph in a block above the limit of the plain reduction: a chain of 200 edges from 3 back to 0 puts
     * everything in one block of 212 edges, which goes to the worklist reducer. The chain is a cycle through both
     * terminals, so it lies on no walk that visits 0 and 3 only at its ends.
     */
    @Test
    public void aCycleOffTheWalkIsPrunedInALargeBlock() {
        List<int[]> list = new ArrayList<>(List.of(OFF_THE_WALK));
        int previous = 3;
        for (int i = 0; i < 199; i++) {
            list.add(new int[] {previous, 8 + i});
            previous = 8 + i;
        }
        list.add(new int[] {previous, 0});
        int[][] es = list.toArray(new int[0][]);
        double[] p = constant(es.length, 0.5);
        TwoTerminal tt = new TwoTerminal(8 + 199, es, true);
        assertEquals(1, tt.biconnectedComponents().size());
        assertTrue(es.length > TwoTerminal.MAX_BLOCK_EDGES);
        assertArrayEquals(new int[] {0, 1, 2, 3}, CoreReducer.onWalks(es, directed(es.length), 0, 3));
        // Without the pruning the two cycles and their four links would stay: twelve edges.
        assertEquals(1, CoreReducer.reduce(es, p, true, 0, 3).edges().length);
        double expected = Probability.union(0.25, 0.25);
        assertEquals(expected, tt.reliabilityCached(0, 3, p), 1e-12);
        Estimate e = tt.reliabilityEstimate(0, 3, p);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(expected, e.lower(), 1e-12);
        assertEquals(1, tt.estimateProfile().get("cores_enumerated").longValue());
    }

    /** The bridge network with arcs both ways across the middle: the cycle 1-2-1 lies on walks and stays. */
    @Test
    public void aCycleOnTheWalkIsKept() {
        int[][] es = {{0, 1}, {0, 2}, {1, 3}, {2, 3}, {1, 2}, {2, 1}};
        double[] p = {0.9, 0.8, 0.7, 0.6, 0.5, 0.4};
        assertArrayEquals(new int[] {0, 1, 2, 3, 4, 5}, CoreReducer.onWalks(es, directed(es.length), 0, 3));
        assertEquals(6, CoreReducer.reduce(es, p, true, 0, 3).edges().length);
        TwoTerminal tt = new TwoTerminal(4, es, true);
        assertEquals(6, tt.decompose(0, 3).get(0).core().size());
        double expected = TwoTerminal.enumerate(4, es, true, 0, 3, p);
        assertEquals(expected, tt.reliabilityCached(0, 3, p), 1e-12);
        assertEquals(expected, tt.reliabilityEstimate(0, 3, p).lower(), 1e-12);
        // From 3 nothing leaves, and an edge into the entry or out of the exit lies on no walk.
        assertArrayEquals(new int[0], CoreReducer.onWalks(es, directed(es.length), 3, 0));
        assertArrayEquals(new int[] {4}, CoreReducer.onWalks(es, directed(es.length), 1, 2));
        assertEquals(0.0, tt.reliabilityCached(3, 0, p));
    }

    /**
     * A pair with the entry equal to the exit keeps all edges; the closure pair (x, x) splits x into a source and a
     * new sink first, so its edges are pruned between two distinct terminals. Here x = 0 returns through 1 and 2,
     * vertices 3 and 4 form a cycle that never returns to x, and 5 and 6 one that x never reaches.
     */
    @Test
    public void entryEqualToExit() {
        int[][] es = {
            {0, 1}, {0, 2}, {1, 0}, {2, 0},
            {1, 3}, {3, 4}, {4, 3}, {2, 4},
            {6, 5}, {5, 6}, {5, 1}, {6, 2}};
        double[] p = {0.9, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2, 0.35, 0.45, 0.55, 0.65};
        int[] all = new int[es.length];
        Arrays.setAll(all, i -> i);
        assertArrayEquals(all, CoreReducer.onWalks(es, directed(es.length), 0, 0));
        assertArrayEquals(all, CoreReducer.onWalks(es, directed(es.length), 3, 3));

        int[][] split = new int[es.length][];
        for (int i = 0; i < es.length; i++) {
            split[i] = new int[] {es[i][0], es[i][1] == 0 ? 7 : es[i][1]};
        }
        assertArrayEquals(new int[] {0, 1, 2, 3}, CoreReducer.onWalks(split, directed(es.length), 0, 7));
        double expected = Probability.union(0.9 * 0.7, 0.8 * 0.6);
        assertEquals(expected, TestTwoTerminal.selfByEnumeration(7, es, true, 0, p), 1e-12);
        TwoTerminal tt = new TwoTerminal(7, es, true);
        assertEquals(expected, tt.selfReliability(0, p), 1e-12);
        assertEquals(expected, tt.selfReliabilityCached(0, p), 1e-12);
        Estimate e = tt.selfReliabilityEstimate(0, p);
        assertEquals(Estimate.Method.EXACT, e.method());
        assertEquals(expected, e.lower(), 1e-12);
        for (int x = 1; x < 7; x++) {
            assertEquals(TestTwoTerminal.selfByEnumeration(7, es, true, x, p), tt.selfReliabilityCached(x, p), 1e-12,
                    "vertex " + x);
        }
    }

    /** The edges of the simple paths from s to t in the graph of all edges, by depth-first search. */
    private static Set<Integer> simplePathEdges(int n, int[][] es, boolean[] und, int s, int t) {
        Set<Integer> used = new HashSet<>();
        boolean[] onPath = new boolean[n];
        onPath[s] = true;
        walk(es, und, s, t, onPath, new ArrayList<>(), used);
        return used;
    }

    private static void walk(int[][] es, boolean[] und, int u, int t, boolean[] onPath, List<Integer> path,
            Set<Integer> used) {
        if (u == t) {
            used.addAll(path);
            return;
        }
        for (int i = 0; i < es.length; i++) {
            int v;
            if (es[i][0] == u) {
                v = es[i][1];
            } else if (und[i] && es[i][1] == u) {
                v = es[i][0];
            } else {
                continue;
            }
            if (onPath[v]) {
                continue;
            }
            onPath[v] = true;
            path.add(i);
            walk(es, und, v, t, onPath, path, used);
            path.remove(path.size() - 1);
            onPath[v] = false;
        }
    }

    /**
     * Random directed and mixed graphs with cycles: the kept edges contain every edge of every simple path from s to
     * t, and the reliability of the kept edges, of the reduced core and of every evaluation of TwoTerminal equals the
     * enumeration of all worlds of all edges.
     */
    @Test
    public void randomGraphsAgreeWithWorldEnumeration() {
        Random rnd = new Random(49);
        int pruned = 0;
        for (int round = 0; round < 600; round++) {
            int n;
            int[][] es;
            boolean[] und;
            double[] p;
            if (round % 3 == 2) {
                TestTwoTerminal.Mixed g = TestTwoTerminal.randomMixed(rnd, 15, 0.1);
                n = g.n();
                es = g.edges();
                und = g.undirected();
                p = g.p();
            } else {
                n = 5 + rnd.nextInt(4);
                List<int[]> list = new ArrayList<>();
                for (int u = 0; u < n; u++) {
                    for (int v = 0; v < n; v++) {
                        if (u != v && rnd.nextDouble() < 0.35 && list.size() < 16) {
                            list.add(new int[] {u, v});
                        }
                    }
                }
                es = list.toArray(new int[0][]);
                und = directed(es.length);
                p = TestTwoTerminal.probabilities(rnd, es.length);
            }
            int s = rnd.nextInt(n);
            int t = (s + 1 + rnd.nextInt(n - 1)) % n;
            int[] keep = CoreReducer.onWalks(es, und, s, t);
            Set<Integer> kept = new HashSet<>();
            for (int i : keep) {
                kept.add(i);
            }
            assertTrue(kept.containsAll(simplePathEdges(n, es, und, s, t)), "round " + round);
            if (keep.length < es.length) {
                pruned++;
            }
            double expected = TwoTerminal.enumerate(n, es, und, s, t, p);
            int[][] kes = new int[keep.length][];
            boolean[] kund = new boolean[keep.length];
            double[] kp = new double[keep.length];
            for (int i = 0; i < keep.length; i++) {
                kes[i] = es[keep[i]];
                kund[i] = und[keep[i]];
                kp[i] = p[keep[i]];
            }
            assertEquals(expected, TwoTerminal.enumerate(n, kes, kund, s, t, kp), 1e-12, "round " + round);
            CoreReducer.Core core = CoreReducer.reduce(es, p, und, s, t);
            assertEquals(expected, core.edges().length == 0 ? 0.0
                    : TwoTerminal.enumerate(n, core.edges(), core.undirected(), s, t, core.q()), 1e-12,
                    "round " + round);
            TwoTerminal tt = new TwoTerminal(n, es, und);
            assertEquals(expected, tt.reliability(s, t, p), 1e-12, "round " + round);
            assertEquals(expected, tt.reliabilityCached(s, t, p), 1e-12, "round " + round);
            Estimate e = tt.reliabilityEstimate(s, t, p);
            assertEquals(Estimate.Method.EXACT, e.method(), "round " + round);
            assertEquals(expected, e.lower(), 1e-12, "round " + round);
            if (round % 3 != 2) {
                int x = rnd.nextInt(n);
                assertEquals(TestTwoTerminal.selfByEnumeration(n, es, true, x, p), tt.selfReliabilityCached(x, p),
                        1e-12, "round " + round);
            }
        }
        assertTrue(pruned > 100, "many random graphs have edges off the walks: " + pruned);
    }

    /** A k x k grid with edges to the right and down; vertex r k + c is at row r and column c. */
    private static int[][] grid(int k) {
        List<int[]> list = new ArrayList<>();
        for (int r = 0; r < k; r++) {
            for (int c = 0; c < k; c++) {
                if (c + 1 < k) {
                    list.add(new int[] {r * k + c, r * k + c + 1});
                }
                if (r + 1 < k) {
                    list.add(new int[] {r * k + c, (r + 1) * k + c});
                }
            }
        }
        return list.toArray(new int[0][]);
    }

    /** A counter that fails on its first call and answers a count of 0.25 on every later one. */
    private void counterFailingOnce() throws IOException {
        Path marker = temporary.resolve("called-" + System.nanoTime());
        Path script = Files.createTempFile(temporary, "counter-", ".sh");
        Files.writeString(script, "#!/bin/sh\nif [ -e '" + marker + "' ]; then\n  printf 'c s exact 0.25\\n'\n"
                + "  exit 0\nfi\n: > '" + marker + "'\nexit 1\n");
        assertTrue(script.toFile().setExecutable(true));
        System.setProperty("probmat.counter", script.toString());
    }

    private static void restore(String value) {
        if (value == null) {
            System.clearProperty("probmat.counter");
        } else {
            System.setProperty("probmat.counter", value);
        }
    }

    /**
     * In a directed grid the cores from (0, 0) and from (0, 1) to the far corner both exceed the enumeration. The
     * counter fails on the first; the second core is still sent to it. In the undirected grid the cores of the two
     * pairs differ only near the terminals, and the second pair skips the counter after the first failed.
     */
    @Test
    public void aDirectedBlockTriesTheCounterOncePerCore() throws IOException {
        assumeTrue(Files.isExecutable(Path.of("/bin/sh")));
        String previous = System.getProperty("probmat.counter");
        int k = 5;
        int[][] es = grid(k);
        double[] p = constant(es.length, 0.95);
        int far = k * k - 1;
        try {
            counterFailingOnce();
            TwoTerminal directed = new TwoTerminal(k * k, es, true);
            assertTrue(CoreReducer.reduce(es, p, true, 1, far).edges().length > TwoTerminal.MAX_CORE_EDGES);
            Estimate first = directed.reliabilityEstimate(0, far, p);
            assertNotEquals(Estimate.Method.EXTERNAL, first.method());
            Estimate second = directed.reliabilityEstimate(1, far, p);
            assertEquals(Estimate.Method.EXTERNAL, second.method());
            assertEquals(0.75, second.lower(), 1e-12);
            assertEquals(1, directed.estimateProfile().get("cores_external").longValue());
            assertEquals(1, directed.estimateProfile().get("blocks_too_slow_for_counter").longValue());

            counterFailingOnce();
            TwoTerminal undirected = new TwoTerminal(k * k, es, false);
            assertTrue(CoreReducer.reduce(es, p, false, 1, far).edges().length > TwoTerminal.MAX_CORE_EDGES);
            assertNotEquals(Estimate.Method.EXTERNAL, undirected.reliabilityEstimate(0, far, p).method());
            assertNotEquals(Estimate.Method.EXTERNAL, undirected.reliabilityEstimate(1, far, p).method());
            assertEquals(0, undirected.estimateProfile().get("cores_external").longValue());
        } finally {
            restore(previous);
        }
    }
}
