package org.probmat.closure;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.probmat.prob.DnfBounds;
import org.probmat.prob.Estimate;

/**
 * Sound bounds on two-terminal reliability in one graph with independent edges, for many pairs of terminals: the
 * adjacency is built once, and each pair costs a few searches and a linear fixpoint.
 * <ul>
 * <li><b>Below:</b> the probability that one of k probable s-t paths is present. The paths come from Dijkstra's
 * algorithm on the weights -log q, with a penalty on the edges of the paths already found. Each path is a term of
 * the path lineage, so this sub-DNF implies reachability; {@link DnfBounds} evaluates it, exactly when its budget
 * suffices, and its lower bound is used.</li>
 * <li><b>Above, by walks:</b> by the union bound, the reliability is at most the sum over the simple s-t paths of
 * their probabilities. Every simple path is a non-backtracking walk that leaves s, never returns to it, and stops when
 * it first reaches t, so the sum over these walks of the product of the probabilities of their edges is an upper
 * bound. It is the least nonnegative solution f* of f = 1_t + B f over the arcs, where 1_t marks the arcs into t and
 * B maps an arc (u, v) to the arcs (v, w) of the other edges at v, weighted by their probabilities: the series
 * B^0 1_t + B^1 1_t + ... increases to f*. Any f &ge; 0 with f &ge; 1_t + B f dominates every partial sum, by
 * induction, and so dominates f*. Such an f is computed by a Gauss-Seidel iteration on the slightly larger matrix
 * (1 + 1e-6) B, which leaves a margin for the error of the iteration, and then the inequality is checked arc by
 * arc. Gauss-Seidel steps f(a) := (1_t + B f)(a) on the plain matrix then lower f towards f* and keep the inequality,
 * since f only decreases and B is nonnegative. Products and sums in the certificate and the final bound round
 * upwards, including positive underflow. If the first iteration diverges or the check fails, this bound is 1.</li>
 * <li><b>Above, by cuts:</b> t is unreachable as soon as every edge of some s-t cut fails. The cuts are the layers of
 * a breadth-first search from s, the edges that raise the distance from i - 1 to i for i up to the distance of t, and
 * the same backwards from t: an edge raises the distance from s by at most one, so every path crosses every layer.
 * The probability that every edge of one of these cuts fails, a monotone DNF over the failures, bounds the
 * unreliability from below. This bound is the tighter one when the walk sum exceeds 1, for well-connected pairs.</li>
 * </ul>
 * <p>
 * <b>Mixed graphs.</b> The graph may have directed and undirected edges. Every bound works on the arcs: one arc from
 * u to v for a directed edge, two arcs u to v and v to u for an undirected edge, and every arc carries the variable of
 * its edge, so the two arcs of an undirected edge are one variable. In a world, t is reachable from s exactly when
 * the arcs of the present edges contain an s-t path. The three arguments only use this:
 * <ul>
 * <li>a path that Dijkstra's algorithm finds on the arcs is simple, so its edges are distinct and, all present, take s
 * to t, each in the direction of its arc; the OR of the k paths over the edge variables implies reachability;</li>
 * <li>a simple s-t path in a world uses distinct edges, each through one of its arcs, and it never takes the reverse
 * arc of the edge it just used, since that would return to the vertex it came from; so it is one of the
 * non-backtracking walks over the arcs that the walk sum counts, and its probability is the product of the
 * probabilities of its edges, a term of that sum; the union bound over the simple paths then bounds the
 * reliability;</li>
 * <li>the breadth-first distances are those of the arcs, so every arc raises the distance from s by at most one, and
 * every s-t path in a world uses an arc of every layer, whose edge is in the cut of the layer; if every edge of a cut
 * fails, no present arc crosses that layer.</li>
 * </ul>
 * The single-path case is exact: the edges of one simple path form a path in the underlying graph, which
 * holds no other s-t path.
 */
public final class BlockBounds {
    /** The margin of the walk iteration. */
    private static final double DELTA = 1e-6;
    private static final int WALK_ITERATIONS = 2000;
    /** The weight added to the edges of a path found, so that the next search prefers other edges. */
    private static final double PATH_PENALTY = Math.log(2.0);
    /**
     * The expansion steps of the DNF of the cuts. Its terms are large and overlap, so steps are expensive.
     */
    private static final long CUT_BUDGET = 100;

    private final double[] q;
    private final Map<Integer, Integer> local = new HashMap<>();
    private final int nv;
    /** Arcs: tail, head and edge; two per undirected edge. */
    private final int[] tail;
    private final int[] head;
    private final int[] edge;
    /** Arcs out of each vertex, in compressed rows. */
    private final int[] outStart;
    private final int[] outArcs;
    /** Arcs into each vertex, in compressed rows. */
    private final int[] inStart;
    private final int[] inArcs;

    /** Bounds for a graph whose edges are all directed, or all undirected. */
    public BlockBounds(int[][] es, boolean directed, double[] q) {
        this(es, TwoTerminal.uniform(es.length, !directed), q);
    }

    /** Bounds for a mixed graph: edge i is undirected, two arcs with one variable, if undirected[i]. */
    public BlockBounds(int[][] es, boolean[] undirected, double[] q) {
        this.q = q;
        List<int[]> arcs = new ArrayList<>();
        for (int i = 0; i < es.length; i++) {
            if (q[i] <= 0.0 || es[i][0] == es[i][1]) {
                continue;
            }
            int u = local.computeIfAbsent(es[i][0], k -> local.size());
            int v = local.computeIfAbsent(es[i][1], k -> local.size());
            arcs.add(new int[] {u, v, i});
            if (undirected[i]) {
                arcs.add(new int[] {v, u, i});
            }
        }
        nv = local.size();
        int na = arcs.size();
        tail = new int[na];
        head = new int[na];
        edge = new int[na];
        for (int a = 0; a < na; a++) {
            tail[a] = arcs.get(a)[0];
            head[a] = arcs.get(a)[1];
            edge[a] = arcs.get(a)[2];
        }
        outStart = new int[nv + 1];
        inStart = new int[nv + 1];
        for (int a = 0; a < na; a++) {
            outStart[tail[a] + 1]++;
            inStart[head[a] + 1]++;
        }
        for (int v = 0; v < nv; v++) {
            outStart[v + 1] += outStart[v];
            inStart[v + 1] += inStart[v];
        }
        outArcs = new int[na];
        inArcs = new int[na];
        int[] o = Arrays.copyOf(outStart, nv);
        int[] in = Arrays.copyOf(inStart, nv);
        for (int a = 0; a < na; a++) {
            outArcs[o[tail[a]]++] = a;
            inArcs[in[head[a]]++] = a;
        }
    }

    /**
     * Bounds on the reliability from s to t (vertices of the edges given), with k paths below; the DNF of the paths
     * is evaluated with at most budget expansion steps, that of the cuts with at most {@link #CUT_BUDGET}.
     */
    public Estimate bounds(int s, int t, int k, long budget) {
        Integer ls = local.get(s);
        Integer lt = local.get(t);
        if (ls == null || lt == null) {
            return Estimate.exact(0.0);
        }
        int[] fromS = hops(ls, true);
        if (fromS[lt] == Integer.MAX_VALUE) {
            return Estimate.exact(0.0);
        }
        int[] toT = hops(lt, false);
        List<BitSet> selected = paths(ls, lt, k);
        BitSet allEdges = new BitSet();
        for (int e : edge) {
            allEdges.set(e);
        }
        if (selected.size() == 1 && selected.get(0).equals(allEdges)) {
            return DnfBounds.estimate(selected, q, budget);
        }
        Estimate pathEstimate = DnfBounds.bounds(selected, q, budget);
        double lower = org.probmat.prob.Probability.down(pathEstimate.lower());
        double upper = Math.min(1.0, walks(ls, lt, toT));
        if (upper > lower) {
            upper = Math.min(upper, cuts(ls, lt, fromS, toT, Math.min(budget, CUT_BUDGET)));
        }
        return Estimate.bounds(lower, Math.max(lower, upper));
    }

    /** Breadth-first distances from start, along the arcs or against them. */
    private int[] hops(int start, boolean forward) {
        int[] d = new int[nv];
        Arrays.fill(d, Integer.MAX_VALUE);
        d[start] = 0;
        int[] queue = new int[nv];
        int qh = 0;
        int qt = 0;
        queue[qt++] = start;
        while (qh < qt) {
            int u = queue[qh++];
            int from = forward ? outStart[u] : inStart[u];
            int to = forward ? outStart[u + 1] : inStart[u + 1];
            for (int i = from; i < to; i++) {
                int a = forward ? outArcs[i] : inArcs[i];
                int w = forward ? head[a] : tail[a];
                if (d[w] == Integer.MAX_VALUE) {
                    d[w] = d[u] + 1;
                    queue[qt++] = w;
                }
            }
        }
        return d;
    }

    /** 1 - Pr(every edge of some layer cut fails), a lower bound on the failure DNF taken from DnfBounds. */
    private double cuts(int s, int t, int[] fromS, int[] toT, long budget) {
        int layersS = fromS[t];
        int layersT = toT[s];
        List<BitSet> cuts = new ArrayList<>();
        for (int i = 0; i < layersS + layersT; i++) {
            cuts.add(new BitSet());
        }
        for (int a = 0; a < tail.length; a++) {
            int u = tail[a];
            int v = head[a];
            if (fromS[u] != Integer.MAX_VALUE && fromS[v] == fromS[u] + 1 && fromS[v] <= layersS) {
                cuts.get(fromS[v] - 1).set(edge[a]);
            }
            if (toT[v] != Integer.MAX_VALUE && toT[u] == toT[v] + 1 && toT[u] <= layersT) {
                cuts.get(layersS + toT[u] - 1).set(edge[a]);
            }
        }
        double[] fail = new double[q.length];
        for (int i = 0; i < q.length; i++) {
            fail[i] = org.probmat.prob.Probability.down(1.0 - q[i]);
        }
        double upper = org.probmat.prob.Probability.up(1.0 - DnfBounds.bounds(cuts, fail, budget).lower());
        for (BitSet cut : cuts) {
            double any = 0.0;
            for (int e = cut.nextSetBit(0); e >= 0; e = cut.nextSetBit(e + 1)) {
                any = org.probmat.prob.Probability.unionUpper(any, q[e]);
            }
            upper = Math.min(upper, any);
        }
        return upper;
    }

    /**
     * The certified upper bound on the sum over non-backtracking walks from s to t; infinite if there is none. The
     * arcs are updated in the order of the distance of their head to t, so that one sweep carries the values from t
     * along all shortest paths and only the cycles need further sweeps.
     */
    private double walks(int s, int t, int[] toT) {
        int na = tail.length;
        Integer[] order = new Integer[na];
        for (int a = 0; a < na; a++) {
            order[a] = a;
        }
        Arrays.sort(order, (x, y) -> Integer.compare(toT[head[x]], toT[head[y]]));
        double[] f = new double[na];
        boolean converged = false;
        for (int it = 0; it < WALK_ITERATIONS && !converged; it++) {
            double change = 0;
            for (int a : order) {
                if (toT[head[a]] == Integer.MAX_VALUE) {
                    continue;
                }
                double v = multiplyUp(next(a, s, t, f), head[a] == t ? 1.0 : 1.0 + DELTA);
                if (v > 1e9) {
                    return Double.POSITIVE_INFINITY;
                }
                if (v > 0) {
                    change = Math.max(change, (v - f[a]) / v);
                }
                f[a] = v;
            }
            converged = change < DELTA / 100;
        }
        for (int a = 0; a < na; a++) {
            if (f[a] < next(a, s, t, f)) {
                return Double.POSITIVE_INFINITY;
            }
        }
        for (int it = 0; it < WALK_ITERATIONS; it++) {
            double change = 0;
            for (int a : order) {
                double v = next(a, s, t, f);
                if (f[a] > 0) {
                    change = Math.max(change, (f[a] - v) / f[a]);
                }
                f[a] = v;
            }
            if (change < 1e-13) {
                break;
            }
        }
        double total = 0;
        for (int i = outStart[s]; i < outStart[s + 1]; i++) {
            int a = outArcs[i];
            total = addUp(total, multiplyUp(q[edge[a]], f[a]));
        }
        return total;
    }

    /** The right-hand side of f = 1_t + B f at arc a: 1 into t, 0 into s, the weighted continuations otherwise. */
    private double next(int a, int s, int t, double[] f) {
        int v = head[a];
        if (v == t) {
            return 1.0;
        }
        if (v == s) {
            return 0.0;
        }
        double sum = 0;
        for (int i = outStart[v]; i < outStart[v + 1]; i++) {
            int b = outArcs[i];
            if (edge[b] != edge[a] && head[b] != s) {
                sum = addUp(sum, multiplyUp(q[edge[b]], f[b]));
            }
        }
        return sum;
    }

    private static double multiplyUp(double a, double b) {
        if (a == 0 || b == 0) return 0;
        if (a == 1 || b == 1) return a * b;
        return Math.nextUp(a * b);
    }

    private static double addUp(double a, double b) {
        if (a == 0 || b == 0) return a + b;
        return Math.nextUp(a + b);
    }

    /**
     * Up to k distinct s-t paths as sets of edges, each the most probable one after the edges of the paths before it
     * have had their weight -log q raised by a penalty.
     */
    private List<BitSet> paths(int s, int t, int k) {
        double[] w = new double[q.length];
        for (int i = 0; i < q.length; i++) {
            w[i] = q[i] > 0.0 ? -Math.log(q[i]) : Double.POSITIVE_INFINITY;
        }
        List<BitSet> out = new ArrayList<>();
        Set<BitSet> seen = new HashSet<>();
        for (int attempt = 0; attempt < 2 * k && out.size() < k; attempt++) {
            BitSet path = shortestPath(s, t, w);
            if (path == null) {
                break;
            }
            if (seen.add(path)) {
                out.add(path);
            }
            for (int e = path.nextSetBit(0); e >= 0; e = path.nextSetBit(e + 1)) {
                w[e] += PATH_PENALTY;
            }
        }
        return out;
    }

    /** Dijkstra's algorithm with a binary heap of (distance, vertex) entries and lazy deletion. */
    private BitSet shortestPath(int s, int t, double[] w) {
        double[] dist = new double[nv];
        int[] via = new int[nv];
        Arrays.fill(dist, Double.POSITIVE_INFINITY);
        dist[s] = 0;
        double[] hd = new double[tail.length + 1];
        int[] hv = new int[tail.length + 1];
        int size = 0;
        hd[size] = 0;
        hv[size++] = s;
        while (size > 0) {
            double d = hd[0];
            int u = hv[0];
            size--;
            hd[0] = hd[size];
            hv[0] = hv[size];
            for (int i = 0;;) {
                int c = 2 * i + 1;
                if (c >= size) {
                    break;
                }
                if (c + 1 < size && hd[c + 1] < hd[c]) {
                    c++;
                }
                if (hd[c] >= hd[i]) {
                    break;
                }
                double td = hd[i];
                hd[i] = hd[c];
                hd[c] = td;
                int tv = hv[i];
                hv[i] = hv[c];
                hv[c] = tv;
                i = c;
            }
            if (d > dist[u]) {
                continue;
            }
            if (u == t) {
                break;
            }
            for (int i = outStart[u]; i < outStart[u + 1]; i++) {
                int a = outArcs[i];
                double nd = d + w[edge[a]];
                int v = head[a];
                if (nd < dist[v]) {
                    dist[v] = nd;
                    via[v] = a;
                    int j = size++;
                    hd[j] = nd;
                    hv[j] = v;
                    while (j > 0 && hd[(j - 1) / 2] > hd[j]) {
                        int p = (j - 1) / 2;
                        double td = hd[p];
                        hd[p] = hd[j];
                        hd[j] = td;
                        int tv = hv[p];
                        hv[p] = hv[j];
                        hv[j] = tv;
                        j = p;
                    }
                }
            }
        }
        if (dist[t] == Double.POSITIVE_INFINITY) {
            return null;
        }
        BitSet path = new BitSet();
        for (int v = t; v != s; v = tail[via[v]]) {
            path.set(edge[via[v]]);
        }
        return path;
    }
}
