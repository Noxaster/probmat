package org.probmat.closure;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;

import org.probmat.prob.Estimate;
import org.probmat.prob.Probability;

/**
 * Two-terminal reliability of a reduced network by factoring (Satyanarayana and Chang, Networks 1983) with the
 * series-parallel reductions of {@link CoreReducer} after every step (Wood, Networks 1985), refined best first until
 * the bounds give an epsilon-approximation in the sense of Olteanu, Huang and Koch (ICDE 2010).
 * <p>
 * Factoring on an uncertain edge e with probability q gives R(G) = q R(G | e present) + (1 - q) R(G - e). In the
 * present branch an undirected edge is contracted and a directed one becomes certain. Every leaf of the factoring
 * tree carries the product w of the probabilities of its branches and sound bounds [L, U] on the reliability of its
 * network: exact when the network has at most {@link #LEAF_EDGES} edges after the reductions or its terminals are
 * joined by certain edges or separated, otherwise the path and cut bounds of {@link BlockBounds}. The sums of w L and
 * w U over the leaves bound R(G). The leaf with the largest w (U - L) is factored next, as in the incremental
 * algorithm of Olteanu, Huang and Koch, until the bounds are at most 2 {@link Estimate#EPSILON} apart, the factoring
 * finishes, {@code -Dprobmat.factoringNodes} leaves (default 20,000) have been created, or the call has run for
 * {@code -Dprobmat.factoringSeconds} (default 10). The calls together have a budget of
 * {@code -Dprobmat.factoringTotalSeconds} (default 600), which callers check with {@link #withinBudget()}.
 * <p>
 * The reductions and the weights of the branches round their products, so the bounds of a leaf whose network was
 * reduced and the returned bounds are widened by {@link #SLACK}.
 */
public final class FactoringReliability {
    /** Networks with at most this many edges after the reductions are enumerated. */
    public static final int LEAF_EDGES = Integer.getInteger("probmat.factoringLeafEdges", 12);
    /** The largest number of leaves created. */
    public static final long MAX_NODES = Long.getLong("probmat.factoringNodes", 20_000L);
    /** The wall-clock limit of one call, in seconds. */
    public static final double SECONDS = Double.parseDouble(System.getProperty("probmat.factoringSeconds", "10"));
    /** The wall-clock budget of all calls together, in seconds. */
    public static final double TOTAL_SECONDS =
            Double.parseDouble(System.getProperty("probmat.factoringTotalSeconds", "600"));
    /** The rounding margin of the reductions. */
    static final double SLACK = 1e-12;

    private static final java.util.concurrent.atomic.AtomicLong NANOS = new java.util.concurrent.atomic.AtomicLong();
    private static final java.util.concurrent.atomic.AtomicLong CALLS = new java.util.concurrent.atomic.AtomicLong();
    private static final java.util.concurrent.atomic.AtomicLong APPROXIMATED =
            new java.util.concurrent.atomic.AtomicLong();

    private final int s;
    private final int t;
    private final int paths;
    private final long budget;

    private record Leaf(int[][] es, boolean[] und, double[] q, double w, double lower, double upper) {
        double gap() {
            return w * (upper - lower);
        }
    }

    private FactoringReliability(int s, int t, int paths, long budget) {
        this.s = s;
        this.t = t;
        this.paths = paths;
        this.budget = budget;
    }

    /**
     * The reliability from s to t of the edges es (pairs of vertices) with probabilities q, edge i undirected when
     * undirected[i]: exact, an epsilon-approximation, or sound bounds; paths and budget are passed to
     * {@link BlockBounds#bounds} for the leaves.
     */
    public static Estimate estimate(int[][] es, boolean[] undirected, double[] q, int s, int t, int paths,
            long budget) {
        return estimate(es, undirected, q, s, t, paths, budget, MAX_NODES);
    }

    /** As {@link #estimate(int[][], boolean[], double[], int, int, int, long)}, with a limit on the leaves. */
    public static Estimate estimate(int[][] es, boolean[] undirected, double[] q, int s, int t, int paths,
            long budget, long maxNodes) {
        if (s == t) {
            return Estimate.exact(1.0);
        }
        long t0 = System.nanoTime();
        CALLS.incrementAndGet();
        try {
            Estimate e = new FactoringReliability(s, t, paths, budget).run(es, undirected, q, maxNodes,
                    t0 + (long) (SECONDS * 1e9));
            if (e.hasValue()) {
                APPROXIMATED.incrementAndGet();
            }
            return e;
        } finally {
            NANOS.addAndGet(System.nanoTime() - t0);
        }
    }

    /** Whether the calls so far have used less than their total budget of seconds. */
    public static boolean withinBudget() {
        return NANOS.get() < TOTAL_SECONDS * 1e9;
    }

    /** Calls, calls that reached an epsilon-approximation or the exact value, and seconds spent. */
    public static Map<String, Number> statistics() {
        Map<String, Number> m = new java.util.LinkedHashMap<>();
        m.put("calls", CALLS.get());
        m.put("approximated", APPROXIMATED.get());
        m.put("seconds", NANOS.get() / 1e9);
        return m;
    }

    private Estimate run(int[][] es, boolean[] und, double[] q, long maxNodes, long deadline) {
        PriorityQueue<Leaf> open = new PriorityQueue<>((a, b) -> Double.compare(b.gap(), a.gap()));
        double closedLower = 0.0;
        double closedUpper = 0.0;
        Leaf root = leaf(es, und, q, 1.0);
        long nodes = 1;
        if (root.lower == root.upper) {
            return Estimate.exact(root.lower);
        }
        open.add(root);
        while (true) {
            double lower = closedLower;
            double upper = closedUpper;
            for (Leaf l : open) {
                lower = Probability.down(lower + Probability.down(l.w * l.lower));
                upper = Probability.up(upper + Probability.up(l.w * l.upper));
            }
            lower = Math.max(0.0, Math.min(1.0, lower));
            upper = Math.max(lower, Math.min(1.0, upper));
            if (open.isEmpty() && lower == upper) {
                return Estimate.exact(lower);
            }
            if (open.isEmpty() || upper - lower <= 2.0 * Estimate.EPSILON || nodes >= maxNodes
                    || System.nanoTime() > deadline) {
                return Estimate.approx(Math.max(0.0, lower - SLACK), Math.min(1.0, upper + SLACK));
            }
            Leaf l = open.poll();
            int e = branchEdge(l);
            Leaf[] children = {present(l, e), absent(l, e)};
            nodes += 2;
            for (Leaf c : children) {
                if (c.w == 0.0) {
                    continue;
                }
                if (c.lower == c.upper) {
                    closedLower = Probability.down(closedLower + Probability.down(c.w * c.lower));
                    closedUpper = Probability.up(closedUpper + Probability.up(c.w * c.upper));
                } else {
                    open.add(c);
                }
            }
        }
    }

    /** The leaf of the network after the reductions, with its bounds. */
    private Leaf leaf(int[][] es, boolean[] und, double[] q, double w) {
        if (connectedByCertain(es, und, q)) {
            return new Leaf(new int[0][], new boolean[0], new double[0], w, 1.0, 1.0);
        }
        CoreReducer.Core core = CoreReducer.reduce(es, q, und, s, t);
        int[][] ces = core.edges();
        boolean[] cund = core.undirected();
        double[] cq = core.q();
        if (!reachable(ces, cund, cq)) {
            return new Leaf(ces, cund, cq, w, 0.0, 0.0);
        }
        if (connectedByCertain(ces, cund, cq)) {
            return new Leaf(ces, cund, cq, w, 1.0, 1.0);
        }
        if (ces.length <= LEAF_EDGES) {
            double v = TwoTerminal.enumerate(vertices(ces), ces, cund, s, t, cq);
            return new Leaf(ces, cund, cq, w, v, v);
        }
        Estimate b = new BlockBounds(ces, cund, cq).bounds(s, t, paths, budget);
        double lo = Math.max(0.0, b.lower() - SLACK);
        double hi = Math.min(1.0, b.upper() + SLACK);
        return new Leaf(ces, cund, cq, w, lo, hi);
    }

    /** An uncertain edge at the entry, the likeliest first, else at the exit, else the likeliest edge. */
    private int branchEdge(Leaf l) {
        int best = -1;
        for (int pass = 0; pass < 3 && best < 0; pass++) {
            for (int i = 0; i < l.es.length; i++) {
                if (l.q[i] <= 0.0 || l.q[i] >= 1.0) {
                    continue;
                }
                boolean at = pass == 0 ? touches(l.es[i], s) : pass == 1 ? touches(l.es[i], t) : true;
                if (at && (best < 0 || l.q[i] > l.q[best])) {
                    best = i;
                }
            }
        }
        if (best < 0) {
            throw new IllegalStateException("no uncertain edge in an open leaf");
        }
        return best;
    }

    private static boolean touches(int[] edge, int v) {
        return edge[0] == v || edge[1] == v;
    }

    /** The branch in which edge e is present: contracted when undirected, certain when directed. */
    private Leaf present(Leaf l, int e) {
        double w = l.w * l.q[e];
        if (!l.und[e]) {
            double[] q = l.q.clone();
            q[e] = 1.0;
            return leaf(l.es, l.und, q, w);
        }
        int keep = l.es[e][0];
        int drop = l.es[e][1];
        if (drop == s || drop == t) {
            int x = keep;
            keep = drop;
            drop = x;
        }
        if ((keep == s && drop == t) || (keep == t && drop == s)) {
            return new Leaf(new int[0][], new boolean[0], new double[0], w, 1.0, 1.0);
        }
        List<int[]> es = new ArrayList<>();
        List<Boolean> und = new ArrayList<>();
        List<Double> q = new ArrayList<>();
        for (int i = 0; i < l.es.length; i++) {
            if (i == e) {
                continue;
            }
            int u = l.es[i][0] == drop ? keep : l.es[i][0];
            int v = l.es[i][1] == drop ? keep : l.es[i][1];
            if (u == v) {
                continue;
            }
            es.add(new int[] {u, v});
            und.add(l.und[i]);
            q.add(l.q[i]);
        }
        return leaf(es.toArray(new int[0][]), unbox(und), q.stream().mapToDouble(Double::doubleValue).toArray(), w);
    }

    /** The branch in which edge e is absent. */
    private Leaf absent(Leaf l, int e) {
        double w = l.w * (1.0 - l.q[e]);
        int[][] es = new int[l.es.length - 1][];
        boolean[] und = new boolean[es.length];
        double[] q = new double[es.length];
        for (int i = 0, j = 0; i < l.es.length; i++) {
            if (i != e) {
                es[j] = l.es[i];
                und[j] = l.und[i];
                q[j] = l.q[i];
                j++;
            }
        }
        return leaf(es, und, q, w);
    }

    private static boolean[] unbox(List<Boolean> xs) {
        boolean[] r = new boolean[xs.size()];
        for (int i = 0; i < r.length; i++) {
            r[i] = xs.get(i);
        }
        return r;
    }

    /** The number of vertices for {@link TwoTerminal#enumerate}, which relabels them itself. */
    private int vertices(int[][] es) {
        Set<Integer> vs = new HashSet<>(List.of(s, t));
        for (int[] e : es) {
            vs.add(e[0]);
            vs.add(e[1]);
        }
        return vs.size();
    }

    private boolean reachable(int[][] es, boolean[] und, double[] q) {
        return search(es, und, q, 0.0);
    }

    private boolean connectedByCertain(int[][] es, boolean[] und, double[] q) {
        return search(es, und, q, 1.0);
    }

    /** Whether t is reachable from s over the edges whose probability is above (or, for 1, equal to) the threshold. */
    private boolean search(int[][] es, boolean[] und, double[] q, double threshold) {
        Map<Integer, List<Integer>> adj = new HashMap<>();
        for (int i = 0; i < es.length; i++) {
            boolean usable = threshold >= 1.0 ? q[i] >= 1.0 : q[i] > threshold;
            if (!usable) {
                continue;
            }
            adj.computeIfAbsent(es[i][0], k -> new ArrayList<>()).add(es[i][1]);
            if (und[i]) {
                adj.computeIfAbsent(es[i][1], k -> new ArrayList<>()).add(es[i][0]);
            }
        }
        Set<Integer> seen = new HashSet<>(List.of(s));
        Deque<Integer> queue = new ArrayDeque<>(List.of(s));
        while (!queue.isEmpty()) {
            int u = queue.poll();
            if (u == t) {
                return true;
            }
            for (int v : adj.getOrDefault(u, List.of())) {
                if (seen.add(v)) {
                    queue.add(v);
                }
            }
        }
        return false;
    }
}
