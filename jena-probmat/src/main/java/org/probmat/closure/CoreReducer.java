package org.probmat.closure;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Deque;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The series-parallel reduction of {@link TwoTerminal#reduce} with a worklist, linear in the number of edges up to
 * hashing, and with the probability of every reduced edge instead of its formula. The reduction of TwoTerminal
 * rescans all edges after every series step, which is quadratic in the number of edges.
 * <p>
 * The steps are those of TwoTerminal: parallel edges merge into an OR, a non-terminal vertex with one way in and one
 * way out merges its two edges into an AND, and edges that no simple path from entry to exit can use are removed:
 * self-loops, edges at a non-terminal vertex of degree 1 (undirected) or without incoming or outgoing edges
 * (directed), and in a directed graph the edges into the entry or out of the exit. Each step keeps the reliability
 * from entry to exit, so the order of the steps does not matter for the value.
 * <p>
 * Edges of both kinds, directed and undirected, take the steps of a mixed block in the class comment of
 * {@link TwoTerminal}: an undirected edge counts as a way in and a way out of each of its vertices, two edges at a
 * vertex merge into an undirected AND or into a directed one oriented from the edge that can enter to the edge that
 * can leave, an undirected edge that is the only way in or out of a vertex, or that touches the entry or the exit,
 * becomes directed, and parallel edges merge only with edges of the same kind and direction. With edges of one kind
 * only, the steps are exactly those of the directed or the undirected graph.
 * <p>
 * Before these steps, a graph with a directed edge keeps only the edges of {@link #onWalks}: the steps above remove
 * the edges at a vertex without a way in or out, but not a cycle that no path from a to b reaches, or one from which
 * b cannot be reached, nor the edges between such a cycle and the terminals.
 */
public final class CoreReducer {

    /**
     * The reduced edges as pairs of vertices, with their probabilities and, per edge, whether it is undirected (then
     * usable in both directions).
     */
    public record Core(int[][] edges, double[] q, boolean[] undirected) {}

    /** No edge is undirected. */
    private final boolean directed;
    /** Edges of both kinds. */
    private final boolean mixed;
    private final int a;
    private final int b;
    private final List<int[]> ends = new ArrayList<>();
    private final List<Double> prob = new ArrayList<>();
    private final List<Boolean> alive = new ArrayList<>();
    private final List<Boolean> undirectedEdge = new ArrayList<>();
    private final Map<Long, Integer> byEnds = new HashMap<>();
    /** The undirected edges of a mixed graph by their ends; byEnds holds the others. */
    private final Map<Long, Integer> byEndsUndirected = new HashMap<>();
    private final Map<Integer, Set<Integer>> out = new HashMap<>();
    private final Map<Integer, Set<Integer>> in = new HashMap<>();
    private final Deque<Integer> work = new ArrayDeque<>();

    private CoreReducer(boolean directed, boolean mixed, int a, int b) {
        this.directed = directed;
        this.mixed = mixed;
        this.a = a;
        this.b = b;
    }

    /** Reduces the edges es with probabilities q between entry a and exit b, all directed or all undirected. */
    public static Core reduce(int[][] es, double[] q, boolean directed, int a, int b) {
        boolean[] und = new boolean[es.length];
        Arrays.fill(und, !directed);
        int[] keep = onWalks(es, und, a, b);
        if (keep.length < es.length) {
            es = select(es, keep);
            q = select(q, keep);
            und = select(und, keep);
        }
        return new CoreReducer(directed, false, a, b).run(es, q, und);
    }

    /** Reduces the edges es with probabilities q between entry a and exit b; edge i is undirected if undirected[i]. */
    public static Core reduce(int[][] es, double[] q, boolean[] undirected, int a, int b) {
        int[] keep = onWalks(es, undirected, a, b);
        if (keep.length < es.length) {
            es = select(es, keep);
            q = select(q, keep);
            undirected = select(undirected, keep);
        }
        boolean anyUndirected = false;
        boolean anyDirected = false;
        for (boolean u : undirected) {
            anyUndirected |= u;
            anyDirected |= !u;
        }
        return new CoreReducer(!anyUndirected, anyUndirected && anyDirected, a, b).run(es, q, undirected);
    }

    /**
     * The indices, in order, of the edges that a walk from a to b which visits a only at its start and b only at its
     * end can use. A directed edge from u to v is kept when u is not b and is reachable from a without passing through
     * b, and v is not a and reaches b without passing through a; an undirected edge when one of its two directions is
     * kept by that rule. Self-loops go. Every edge of a simple path from a to b is such an edge in every world, since
     * the part of the path before the edge never visits b and the part after it never visits a, and the edges of a
     * world are among all edges. So in every world the remaining edges contain a path from a to b exactly when all
     * edges do, and the reliability from a to b is unchanged. A graph without directed edges, and a pair with a = b,
     * keep all edges: in a block of an undirected graph every edge lies on a simple path between any two vertices.
     */
    public static int[] onWalks(int[][] es, boolean[] undirected, int a, int b) {
        int m = es.length;
        boolean anyDirected = false;
        for (boolean u : undirected) {
            anyDirected |= !u;
        }
        if (a == b || !anyDirected) {
            int[] all = new int[m];
            for (int i = 0; i < m; i++) {
                all[i] = i;
            }
            return all;
        }
        Map<Integer, List<Integer>> leaving = new HashMap<>();
        Map<Integer, List<Integer>> entering = new HashMap<>();
        for (int i = 0; i < m; i++) {
            int u = es[i][0];
            int v = es[i][1];
            if (u == v) {
                continue;
            }
            leaving.computeIfAbsent(u, k -> new ArrayList<>()).add(i);
            entering.computeIfAbsent(v, k -> new ArrayList<>()).add(i);
            if (undirected[i]) {
                leaving.computeIfAbsent(v, k -> new ArrayList<>()).add(i);
                entering.computeIfAbsent(u, k -> new ArrayList<>()).add(i);
            }
        }
        Set<Integer> fromA = search(es, leaving, a, b);
        Set<Integer> toB = search(es, entering, b, a);
        int[] keep = new int[m];
        int k = 0;
        for (int i = 0; i < m; i++) {
            int u = es[i][0];
            int v = es[i][1];
            if (u == v) {
                continue;
            }
            boolean along = u != b && v != a && fromA.contains(u) && toB.contains(v);
            boolean against = undirected[i] && v != b && u != a && fromA.contains(v) && toB.contains(u);
            if (along || against) {
                keep[k++] = i;
            }
        }
        return Arrays.copyOf(keep, k);
    }

    /** The vertices reached from start over the edges listed per vertex, never continuing from stop. */
    private static Set<Integer> search(int[][] es, Map<Integer, List<Integer>> edgesAt, int start, int stop) {
        Set<Integer> seen = new java.util.HashSet<>();
        seen.add(start);
        Deque<Integer> todo = new ArrayDeque<>();
        todo.add(start);
        while (!todo.isEmpty()) {
            int w = todo.poll();
            if (w == stop) {
                continue;
            }
            for (int i : edgesAt.getOrDefault(w, List.of())) {
                int x = es[i][0] == w ? es[i][1] : es[i][0];
                if (seen.add(x)) {
                    todo.add(x);
                }
            }
        }
        return seen;
    }

    private static int[][] select(int[][] xs, int[] keep) {
        int[][] out = new int[keep.length][];
        for (int i = 0; i < keep.length; i++) {
            out[i] = xs[keep[i]];
        }
        return out;
    }

    private static double[] select(double[] xs, int[] keep) {
        double[] out = new double[keep.length];
        for (int i = 0; i < keep.length; i++) {
            out[i] = xs[keep[i]];
        }
        return out;
    }

    private static boolean[] select(boolean[] xs, int[] keep) {
        boolean[] out = new boolean[keep.length];
        for (int i = 0; i < keep.length; i++) {
            out[i] = xs[keep[i]];
        }
        return out;
    }

    private Core run(int[][] es, double[] q, boolean[] undirected) {
        for (int i = 0; i < es.length; i++) {
            add(es[i][0], es[i][1], q[i], undirected[i]);
        }
        for (int v : new ArrayList<>(out.keySet())) {
            work.add(v);
        }
        for (int v : new ArrayList<>(in.keySet())) {
            work.add(v);
        }
        while (!work.isEmpty()) {
            visit(work.poll());
        }
        List<int[]> edges = new ArrayList<>();
        List<Double> ps = new ArrayList<>();
        List<Boolean> und = new ArrayList<>();
        for (int e = 0; e < ends.size(); e++) {
            if (alive.get(e)) {
                edges.add(ends.get(e));
                ps.add(prob.get(e));
                und.add(undirectedEdge.get(e));
            }
        }
        boolean[] flags = new boolean[und.size()];
        for (int i = 0; i < flags.length; i++) {
            flags[i] = und.get(i);
        }
        return new Core(edges.toArray(new int[0][]), ps.stream().mapToDouble(Double::doubleValue).toArray(), flags);
    }

    private long key(int u, int v, boolean undirected) {
        if (undirected && u > v) {
            int t = u;
            u = v;
            v = t;
        }
        return ((long) u << 32) ^ (v & 0xffffffffL);
    }

    private Map<Long, Integer> index(boolean undirected) {
        return mixed && undirected ? byEndsUndirected : byEnds;
    }

    /**
     * Adds an edge, merging it into a parallel one of the same kind, or drops it when no simple path from a to b can
     * use it. In a mixed graph an undirected edge at a or b is added as the directed edge out of a or into b.
     */
    private void add(int u, int v, double p, boolean undirected) {
        if (u == v || (!undirected && (v == a || u == b))) {
            work.add(u);
            work.add(v);
            return;
        }
        if (mixed && undirected && (u == a || v == a || u == b || v == b)) {
            if (u == a || v == b) {
                add(u, v, p, false);
            } else {
                add(v, u, p, false);
            }
            return;
        }
        Integer same = index(undirected).get(key(u, v, undirected));
        if (same != null) {
            prob.set(same, org.probmat.prob.Probability.union(prob.get(same), p));
            return;
        }
        int e = ends.size();
        ends.add(new int[] {u, v});
        prob.add(p);
        alive.add(true);
        undirectedEdge.add(undirected);
        index(undirected).put(key(u, v, undirected), e);
        out.computeIfAbsent(u, k -> new LinkedHashSet<>()).add(e);
        in.computeIfAbsent(v, k -> new LinkedHashSet<>()).add(e);
        if (mixed) {
            work.add(u);
            work.add(v);
        }
    }

    private void remove(int e) {
        alive.set(e, false);
        int u = ends.get(e)[0];
        int v = ends.get(e)[1];
        index(undirectedEdge.get(e)).remove(key(u, v, undirectedEdge.get(e)));
        out.get(u).remove(e);
        in.get(v).remove(e);
        work.add(u);
        work.add(v);
    }

    /** The edges at w: out and in for a directed graph, all incident ones otherwise. */
    private void visit(int w) {
        if (w == a || w == b) {
            return;
        }
        Set<Integer> o = out.getOrDefault(w, Set.of());
        Set<Integer> i = in.getOrDefault(w, Set.of());
        if (mixed) {
            visitMixed(w, o, i);
            return;
        }
        if (directed) {
            if (o.isEmpty() || i.isEmpty()) {
                for (int e : new ArrayList<>(o)) {
                    remove(e);
                }
                for (int e : new ArrayList<>(i)) {
                    remove(e);
                }
            } else if (o.size() == 1 && i.size() == 1) {
                int e1 = i.iterator().next();
                int e2 = o.iterator().next();
                int u = ends.get(e1)[0];
                int v = ends.get(e2)[1];
                double p = prob.get(e1) * prob.get(e2);
                remove(e1);
                remove(e2);
                add(u, v, p, false);
            }
            return;
        }
        int degree = o.size() + i.size();
        if (degree == 1) {
            remove((o.isEmpty() ? i : o).iterator().next());
        } else if (degree == 2) {
            List<Integer> inc = new ArrayList<>(o);
            inc.addAll(i);
            int e1 = inc.get(0);
            int e2 = inc.get(1);
            int u = other(e1, w);
            int v = other(e2, w);
            double p = prob.get(e1) * prob.get(e2);
            remove(e1);
            remove(e2);
            add(u, v, p, true);
        }
    }

    /** The steps of a mixed graph at w; o and i hold the edges stored as leaving and as entering w. */
    private void visitMixed(int w, Set<Integer> o, Set<Integer> i) {
        List<Integer> inc = new ArrayList<>(o);
        inc.addAll(i);
        List<Integer> und = new ArrayList<>();
        int ins = 0;
        int outs = 0;
        for (int e : inc) {
            if (undirectedEdge.get(e)) {
                und.add(e);
            } else if (ends.get(e)[1] == w) {
                ins++;
            } else {
                outs++;
            }
        }
        if (und.isEmpty() && (ins == 0 || outs == 0) || inc.size() == 1) {
            for (int e : inc) {
                remove(e);
            }
        } else if (inc.size() == 2) {
            int e1 = inc.get(0);
            int e2 = inc.get(1);
            double p = prob.get(e1) * prob.get(e2);
            if (undirectedEdge.get(e1) && undirectedEdge.get(e2)) {
                int u = other(e1, w);
                int v = other(e2, w);
                remove(e1);
                remove(e2);
                add(u, v, p, true);
                return;
            }
            boolean e1Enters = !undirectedEdge.get(e1) && ends.get(e1)[1] == w
                    || !undirectedEdge.get(e2) && ends.get(e2)[0] == w;
            int first = e1Enters ? e1 : e2;
            int second = e1Enters ? e2 : e1;
            int u = other(first, w);
            int v = other(second, w);
            remove(e1);
            remove(e2);
            add(u, v, p, false);
        } else if (und.size() == 1 && (ins == 0 || outs == 0)) {
            int e = und.get(0);
            int x = other(e, w);
            double p = prob.get(e);
            remove(e);
            if (ins == 0) {
                add(x, w, p, false);
            } else {
                add(w, x, p, false);
            }
        }
    }

    private int other(int e, int w) {
        return ends.get(e)[0] == w ? ends.get(e)[1] : ends.get(e)[0];
    }
}
