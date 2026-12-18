package org.probmat.prob;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.probmat.lineage.LineageDnf;

/**
 * Exact probability of a monotone DNF over independent variables: certain variables are set to true, variable-disjoint
 * components multiply as an independent OR, and the rest is expanded on the most frequent variable (Shannon), with a
 * memo on the remaining DNF. Beyond its budget, {@link DnfEstimator} gives bounds.
 */
public final class ExactDnf {
    /** The default number of expansion steps before the evaluation gives up with {@link NotComputed}. */
    public static final long DEFAULT_BUDGET = 2_000_000L;

    private final double[] p;
    private final long budget;
    private long steps;
    private final Map<String, Double> memo = new HashMap<>();

    private ExactDnf(double[] p, long budget) {
        this.p = p;
        this.budget = budget;
    }

    /** Pr(OR of the terms), where term i holds when all its variables hold; p[v] is the probability of variable v. */
    public static double probability(List<BitSet> terms, double[] p) {
        return probability(terms, p, DEFAULT_BUDGET);
    }

    /** As {@link #probability(List, double[])}, with at most budget expansion steps; beyond them it throws. */
    public static double probability(List<BitSet> terms, double[] p, long budget) {
        BitSet certain = new BitSet();
        for (int v = 0; v < p.length; v++) {
            if (p[v] >= 1.0) {
                certain.set(v);
            }
        }
        List<BitSet> reduced = new ArrayList<>();
        for (BitSet t : terms) {
            BitSet c = (BitSet) t.clone();
            c.andNot(certain);
            reduced.add(c);
        }
        return new ExactDnf(p, budget).eval(LineageDnf.minimize(reduced));
    }

    private double eval(List<BitSet> terms) {
        EvaluationDeadline.check();
        if (terms.isEmpty()) {
            return 0.0;
        }
        if (++steps > budget) {
            throw new NotComputed("exact evaluation exceeded " + budget + " expansion steps");
        }
        for (BitSet t : terms) {
            if (t.isEmpty()) {
                return 1.0;
            }
        }
        if (terms.size() == 1) {
            double r = 1.0;
            BitSet t = terms.get(0);
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                r *= p[v];
            }
            return r;
        }
        String key = terms.toString();
        Double hit = memo.get(key);
        if (hit != null) {
            return hit;
        }
        List<List<BitSet>> comps = components(terms);
        double r;
        if (comps.size() > 1) {
            double any = 0.0;
            for (List<BitSet> c : comps) {
                any = Probability.union(any, eval(c));
            }
            r = any;
        } else {
            int v = mostFrequent(terms);
            List<BitSet> hi = new ArrayList<>();
            List<BitSet> lo = new ArrayList<>();
            for (BitSet t : terms) {
                if (t.get(v)) {
                    BitSet c = (BitSet) t.clone();
                    c.clear(v);
                    hi.add(c);
                } else {
                    lo.add(t);
                    hi.add(t);
                }
            }
            r = p[v] * eval(LineageDnf.minimize(hi)) + (1.0 - p[v]) * eval(lo);
        }
        memo.put(key, r);
        return r;
    }

    private static int mostFrequent(List<BitSet> terms) {
        Map<Integer, Integer> count = new HashMap<>();
        int best = -1;
        int bestCount = 0;
        for (BitSet t : terms) {
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                int c = count.merge(v, 1, Integer::sum);
                if (c > bestCount) {
                    best = v;
                    bestCount = c;
                }
            }
        }
        return best;
    }

    /** Variable-disjoint groups of terms, by union-find over the first term of each variable: linear in the size. */
    private static List<List<BitSet>> components(List<BitSet> terms) {
        int n = terms.size();
        int[] parent = new int[n];
        for (int i = 0; i < n; i++) {
            parent[i] = i;
        }
        Map<Integer, Integer> owner = new HashMap<>();
        for (int i = 0; i < n; i++) {
            BitSet t = terms.get(i);
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                Integer o = owner.putIfAbsent(v, i);
                if (o != null) {
                    parent[find(parent, i)] = find(parent, o);
                }
            }
        }
        Map<Integer, List<BitSet>> groups = new HashMap<>();
        for (int i = 0; i < n; i++) {
            groups.computeIfAbsent(find(parent, i), k -> new ArrayList<>()).add(terms.get(i));
        }
        return new ArrayList<>(groups.values());
    }

    private static int find(int[] parent, int i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }
}
