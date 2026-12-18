package org.probmat.prob;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.probmat.lineage.LineageDnf;

/**
 * Sound bounds on the probability of a monotone DNF over independent variables, by the expansion of
 * {@link ExactDnf} with a budget of expansion steps. A node that the budget leaves unexpanded gets bounds from its
 * terms alone:
 * <ul>
 * <li>below, the probability of a set of pairwise variable-disjoint terms, chosen greedily by probability, which are
 * independent, so the probability of their OR is 1 - the product of (1 - Pr(term));</li>
 * <li>above, 1 - the product of (1 - Pr(term)) over all terms: the negated terms are decreasing events, which are
 * positively correlated by the Harris-Kleitman inequality, so Pr(no term holds) is at least the product.</li>
 * </ul>
 * An expanded node combines the bounds of its parts by the same formulas as the exact evaluation, the OR of
 * independent components and the Shannon expansion, which are increasing in every argument, so the bounds stay
 * sound. It also keeps its own bounds from its terms when they are tighter, so expanding a node never loosens its
 * bounds, and more budget gives bounds at least as tight: the expansion is depth-first in a fixed order, so the
 * nodes that a smaller budget expands are expanded by every larger one. With enough budget the bounds meet at the
 * exact value.
 */
public final class DnfBounds {
    private final double[] p;
    private final long budget;
    private long steps;
    private boolean cut;
    private record Value(double lower, double upper, double point) {}

    private final Map<String, Value> memo = new HashMap<>();

    private DnfBounds(double[] p, long budget) {
        this.p = p;
        this.budget = budget;
    }

    /**
     * Bounds on Pr(OR of the terms) with at most budget expansion steps; {@link Estimate.Method#EXACT} when the
     * expansion finished within the budget.
     */
    public static Estimate estimate(List<BitSet> terms, double[] p, long budget) {
        return evaluate(terms, p, budget, false);
    }

    /**
     * An epsilon-approximation of Pr(OR of the terms) in the sense of Olteanu, Huang and Koch (ICDE 2010): the
     * expansion of {@link #estimate} restarts with four times the budget until it finishes or its bounds come within
     * 2 {@link Estimate#EPSILON}. Beyond maxBudget it returns the bounds of the last expansion.
     */
    public static Estimate approximate(List<BitSet> terms, double[] p, long budget, long maxBudget) {
        long b = Math.max(1L, budget);
        while (true) {
            Estimate e = estimate(terms, p, b);
            if (e.isExact()) {
                return e;
            }
            if (e.width() <= 2.0 * Estimate.EPSILON || b >= maxBudget) {
                return Estimate.approx(e.lower(), e.upper());
            }
            b = Math.min(maxBudget, b > Long.MAX_VALUE / 4 ? Long.MAX_VALUE : b * 4);
        }
    }

    /** Outward-rounded endpoints, including when the expansion finishes exactly. */
    public static Estimate bounds(List<BitSet> terms, double[] p, long budget) {
        return evaluate(terms, p, budget, true);
    }

    private static Estimate evaluate(List<BitSet> terms, double[] p, long budget, boolean interval) {
        List<BitSet> reduced = new ArrayList<>();
        for (BitSet t : terms) {
            boolean impossible = false;
            BitSet c = new BitSet();
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                impossible |= p[v] <= 0.0;
                if (p[v] < 1.0) {
                    c.set(v);
                }
            }
            if (!impossible) {
                reduced.add(c);
            }
        }
        DnfBounds b = new DnfBounds(p, budget);
        Value r = b.eval(LineageDnf.minimize(reduced));
        return b.cut || interval ? Estimate.bounds(r.lower, r.upper) : Estimate.exact(r.point);
    }

    private Value eval(List<BitSet> terms) {
        if (terms.isEmpty()) {
            return new Value(0.0, 0.0, 0.0);
        }
        for (BitSet t : terms) {
            if (t.isEmpty()) {
                return new Value(1.0, 1.0, 1.0);
            }
        }
        if (terms.size() == 1) {
            return probability(terms.get(0));
        }
        String key = terms.toString();
        Value hit = memo.get(key);
        if (hit != null) {
            return hit;
        }
        List<List<BitSet>> comps = components(terms);
        if (comps.size() == terms.size()) {
            double any = 0.0;
            double lo = 0.0;
            double hi = 0.0;
            for (BitSet t : terms) {
                Value r = probability(t);
                any = Probability.union(any, r.point);
                lo = Probability.unionLower(lo, r.lower);
                hi = Probability.unionUpper(hi, r.upper);
            }
            return new Value(lo, hi, any);
        }
        double[] own = termBounds(terms);
        if (steps >= budget) {
            cut = true;
            Value r = new Value(own[0], own[1], Double.NaN);
            memo.put(key, r);
            return r;
        }
        steps++;
        double lo;
        double hi;
        double point = 0.0;
        if (comps.size() > 1) {
            double anyLo = 0.0;
            double anyHi = 0.0;
            for (List<BitSet> c : comps) {
                Value r = eval(c);
                anyLo = Probability.unionLower(anyLo, r.lower);
                anyHi = Probability.unionUpper(anyHi, r.upper);
                point = Probability.union(point, r.point);
            }
            lo = anyLo;
            hi = anyHi;
        } else {
            int v = mostFrequent(terms);
            List<BitSet> with = new ArrayList<>();
            List<BitSet> without = new ArrayList<>();
            for (BitSet t : terms) {
                if (t.get(v)) {
                    BitSet c = (BitSet) t.clone();
                    c.clear(v);
                    with.add(c);
                } else {
                    without.add(t);
                    with.add(t);
                }
            }
            Value a = eval(LineageDnf.minimize(with));
            Value b = eval(without);
            lo = Probability.down(Probability.down(p[v] * a.lower)
                    + Probability.down(Probability.down(1.0 - p[v]) * b.lower));
            hi = Probability.up(Probability.up(p[v] * a.upper)
                    + Probability.up(Probability.up(1.0 - p[v]) * b.upper));
            point = p[v] * a.point + (1.0 - p[v]) * b.point;
        }
        Value r;
        if (lo == hi) {
            r = new Value(lo, hi, point);
        } else {
            r = new Value(Math.max(lo, own[0]), Math.min(hi, own[1]), point);
            if (r.lower > r.upper) {
                r = new Value(Math.min(lo, own[0]), Math.max(hi, own[1]), point);
            }
        }
        memo.put(key, r);
        return r;
    }

    private Value probability(BitSet t) {
        double r = 1.0;
        double lo = 1.0;
        double hi = 1.0;
        for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
            r *= p[v];
            lo = Probability.down(lo * p[v]);
            hi = Probability.up(hi * p[v]);
        }
        return new Value(lo, hi, r);
    }

    /** Bounds from the terms alone: greedy variable-disjoint terms below, the Harris-Kleitman product above. */
    private double[] termBounds(List<BitSet> terms) {
        double[] pr = new double[terms.size()];
        double[] lower = new double[terms.size()];
        Integer[] order = new Integer[terms.size()];
        double anyUpper = 0.0;
        for (int i = 0; i < pr.length; i++) {
            Value r = probability(terms.get(i));
            pr[i] = r.point;
            lower[i] = r.lower;
            order[i] = i;
            anyUpper = Probability.unionUpper(anyUpper, r.upper);
        }
        java.util.Arrays.sort(order, Comparator.comparingDouble(i -> -pr[i]));
        BitSet used = new BitSet();
        double anyDisjoint = 0.0;
        for (int i : order) {
            if (!terms.get(i).intersects(used)) {
                used.or(terms.get(i));
                anyDisjoint = Probability.unionLower(anyDisjoint, lower[i]);
            }
        }
        return new double[] {anyDisjoint, anyUpper};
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
