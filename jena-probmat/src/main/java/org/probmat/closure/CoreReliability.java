package org.probmat.closure;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;

import org.probmat.prob.Estimate;
import org.probmat.prob.ExternalCounter;
import org.probmat.prob.WeightedCnf;

/**
 * Two-terminal reliability of a core that is too large to enumerate, by the external model counter.
 * <p>
 * The CNF says that t is not reachable from s. It has a variable for every edge, true with the probability of the
 * edge, and a reach variable for every vertex, with the clauses
 * <ul>
 * <li>{@code r_s} and {@code not r_t};</li>
 * <li>for every edge (u, v): {@code not e or not r_u or r_v}, and for an undirected edge also
 * {@code not e or not r_v or r_u}.</li>
 * </ul>
 * For a world of the edges, the reach variables can be satisfied exactly when some set of vertices that contains s,
 * misses t and is closed under the present edges exists, and the vertices reachable from s are the smallest such set.
 * So the count projected onto the edge variables is Pr(t not reachable from s), and the reliability is 1 minus it.
 * Edges of probability 0 are left out, and an edge of probability 1 becomes the clause without its edge literal.
 * <p>
 * In a mixed graph every edge keeps one variable e. A directed edge from u to v gives {@code e and r_u -> r_v}, an
 * undirected edge between u and v both {@code e and r_u -> r_v} and {@code e and r_v -> r_u}. The argument above only
 * uses that the present edges, each in the directions it can be used, close the set of reachable vertices, so the
 * count is again Pr(t not reachable from s).
 */
public final class CoreReliability {

    private CoreReliability() {}

    /** The non-reachability CNF of the edges es (pairs of vertices) with probabilities q. */
    public static WeightedCnf nonReachability(int[][] es, boolean directed, int s, int t, double[] q) {
        return nonReachability(es, TwoTerminal.uniform(es.length, !directed), s, t, q);
    }

    /**
     * The non-reachability CNF of the edges es (pairs of vertices) with probabilities q; edge i is undirected if
     * undirected[i].
     */
    public static WeightedCnf nonReachability(int[][] es, boolean[] undirected, int s, int t, double[] q) {
        WeightedCnf cnf = new WeightedCnf();
        Map<Integer, Integer> reach = new HashMap<>();
        int[] edgeVar = new int[es.length];
        for (int i = 0; i < es.length; i++) {
            if (q[i] > 0.0 && q[i] < 1.0 && es[i][0] != es[i][1]) {
                edgeVar[i] = cnf.variable(q[i]);
                cnf.show(edgeVar[i]);
            }
        }
        int rs = reach.computeIfAbsent(s, k -> cnf.variable());
        int rt = reach.computeIfAbsent(t, k -> cnf.variable());
        cnf.clause(rs);
        cnf.clause(-rt);
        for (int i = 0; i < es.length; i++) {
            if (q[i] <= 0.0 || es[i][0] == es[i][1]) {
                continue;
            }
            int ru = reach.computeIfAbsent(es[i][0], k -> cnf.variable());
            int rv = reach.computeIfAbsent(es[i][1], k -> cnf.variable());
            implication(cnf, edgeVar[i], ru, rv);
            if (undirected[i]) {
                implication(cnf, edgeVar[i], rv, ru);
            }
        }
        return cnf;
    }

    private static void implication(WeightedCnf cnf, int e, int from, int to) {
        if (e == 0) {
            cnf.clause(-from, to);
        } else {
            cnf.clause(-e, -from, to);
        }
    }

    /**
     * The reliability by the external counter within the time limit. Empty when the counter is unavailable or
     * exceeds the limit, and when the count lies within {@link ExternalCounter#CANCELLATION} of 1 although t is
     * reachable; 0 when it lies there and t is unreachable.
     */
    public static OptionalDouble external(int[][] es, boolean directed, int s, int t, double[] q, double seconds) {
        return external(es, TwoTerminal.uniform(es.length, !directed), s, t, q, seconds);
    }

    /** As {@link #external(int[][], boolean, int, int, double[], double)}, for a mixed graph. */
    public static OptionalDouble external(int[][] es, boolean[] undirected, int s, int t, double[] q,
            double seconds) {
        WeightedCnf cnf = nonReachability(es, undirected, s, t, q);
        if (cnf.shown() == 0) {
            return OptionalDouble.of(reachable(es, undirected, s, t, q) ? 1.0 : 0.0);
        }
        OptionalDouble c = ExternalCounter.count(cnf, true, seconds);
        if (c.isPresent() && c.getAsDouble() >= 1.0 - ExternalCounter.CANCELLATION) {
            double[] possible = java.util.Arrays.stream(q).map(p -> p > 0.0 ? 1.0 : 0.0).toArray();
            return reachable(es, undirected, s, t, possible) ? OptionalDouble.empty() : OptionalDouble.of(0.0);
        }
        return c.isPresent() && c.getAsDouble() < 1.0 ? OptionalDouble.of(1.0 - c.getAsDouble())
                : OptionalDouble.empty();
    }

    /** Sound bounds on the reliability from s to t; see {@link BlockBounds}. */
    public static Estimate bounds(int[][] es, boolean directed, int s, int t, double[] q, int paths, long budget) {
        return new BlockBounds(es, directed, q).bounds(s, t, paths, budget);
    }

    /** Sound bounds on the reliability from s to t in a mixed graph; see {@link BlockBounds}. */
    public static Estimate bounds(int[][] es, boolean[] undirected, int s, int t, double[] q, int paths,
            long budget) {
        return new BlockBounds(es, undirected, q).bounds(s, t, paths, budget);
    }

    /** Whether t is reachable from s over the certain edges. */
    private static boolean reachable(int[][] es, boolean[] undirected, int s, int t, double[] q) {
        Map<Integer, List<Integer>> adj = new HashMap<>();
        for (int i = 0; i < es.length; i++) {
            if (q[i] >= 1.0) {
                adj.computeIfAbsent(es[i][0], k -> new ArrayList<>()).add(es[i][1]);
                if (undirected[i]) {
                    adj.computeIfAbsent(es[i][1], k -> new ArrayList<>()).add(es[i][0]);
                }
            }
        }
        Set<Integer> seen = new HashSet<>(List.of(s));
        Deque<Integer> queue = new ArrayDeque<>(List.of(s));
        while (!queue.isEmpty()) {
            int u = queue.poll();
            if (u == t) {
                return true;
            }
            for (int w : adj.getOrDefault(u, List.of())) {
                if (seen.add(w)) {
                    queue.add(w);
                }
            }
        }
        return false;
    }
}
