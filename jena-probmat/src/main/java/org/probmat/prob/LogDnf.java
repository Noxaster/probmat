package org.probmat.prob;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Triple;
import org.probmat.lineage.LineageDnf;

/**
 * The natural logarithm of the probability that a monotone DNF over independent variables is false, computed without
 * the cancellation of 1 - Pr(DNF) and without underflow.
 * <p>
 * Conditioning on consistency divides by probabilities of falsity, Pr(no clause of bottom holds), which are products
 * over independent parts and leave the range of a double long before they reach 0. The evaluation therefore keeps
 * every probability as a logarithm, and forms each probability of falsity as a sum of non-negative products instead
 * of subtracting from 1:
 * <ul>
 * <li>a single term x1 ... xk is false with probability (1 - p1) + p1 (1 - p2) + ... + p1 ... p(k-1) (1 - pk);</li>
 * <li>variable-disjoint parts are false together with the product of their probabilities, a sum of logarithms;</li>
 * <li>a read-once part carries the logarithms of Pr(true) and Pr(false) of every node of its formula: an AND is true
 * with the product over its children, and false with the sum over i of Pr(child i false) times Pr(children before i
 * true); an OR the other way round;</li>
 * <li>any other part is expanded on its most frequent variable x (Shannon), Pr(false) = p Pr(false | x) + (1 - p)
 * Pr(false | not x), with the sum taken in log space, and a memo on the remaining DNF.</li>
 * </ul>
 * Certain variables (p = 1) are dropped from the terms and terms with an impossible variable (p = 0) are dropped; a
 * term that becomes empty makes the DNF true in every world, and its falsity has the logarithm -infinity.
 */
public final class LogDnf {
    /** The number of expansion steps before the evaluation gives up with {@link NotComputed}, as in ExactDnf. */
    public static final long DEFAULT_BUDGET = ExactDnf.DEFAULT_BUDGET;

    /** Parts with more terms than this are first tested for read-once, where the evaluation is linear. */
    static final int READ_ONCE_FROM = 8;

    /** The most variables of a part that is tested for read-once. */
    static final int READ_ONCE_VARIABLES = 4096;

    private final double[] p;
    private final long budget;
    private long steps;
    private final Map<List<BitSet>, Double> memo = new HashMap<>();

    private LogDnf(double[] p, long budget) {
        this.p = p;
        this.budget = budget;
    }

    /** ln Pr(no term of the DNF holds), where p gives the probability of each variable. */
    public static double logFalse(Dnf d, ToDoubleFunction<Triple> p) {
        return logFalse(d, p, DEFAULT_BUDGET);
    }

    /** As {@link #logFalse(Dnf, ToDoubleFunction)}, with at most budget expansion steps; beyond them it throws. */
    public static double logFalse(Dnf d, ToDoubleFunction<Triple> p, long budget) {
        double[] pv = new double[d.variables().size()];
        for (int i = 0; i < pv.length; i++) {
            pv[i] = p.applyAsDouble(d.variables().get(i));
        }
        List<BitSet> reduced = new ArrayList<>();
        for (BitSet t : d.terms()) {
            BitSet c = new BitSet();
            boolean impossible = false;
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                if (pv[v] <= 0.0) {
                    impossible = true;
                    break;
                }
                if (pv[v] < 1.0) {
                    c.set(v);
                }
            }
            if (impossible) {
                continue;
            }
            if (c.isEmpty()) {
                return Double.NEGATIVE_INFINITY;
            }
            reduced.add(c);
        }
        LogDnf eval = new LogDnf(pv, budget);
        double r = 0.0;
        for (List<BitSet> part : components(LineageDnf.minimize(reduced))) {
            r += eval.part(part, d.variables());
        }
        return r;
    }

    /**
     * ln Pr(false) of one variable-disjoint part: read-once if it is, otherwise by Shannon expansion. The read-once
     * test builds the co-occurrence matrix of the variables, so parts with more than {@link #READ_ONCE_VARIABLES}
     * variables go to the expansion directly.
     */
    private double part(List<BitSet> terms, List<Triple> variables) {
        if (terms.size() > READ_ONCE_FROM && variables(terms) <= READ_ONCE_VARIABLES) {
            Map<Integer, Integer> local = new HashMap<>();
            List<Triple> vars = new ArrayList<>();
            List<BitSet> renumbered = new ArrayList<>();
            for (BitSet t : terms) {
                BitSet b = new BitSet();
                for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                    Integer i = local.get(v);
                    if (i == null) {
                        i = vars.size();
                        local.put(v, i);
                        vars.add(variables.get(v));
                    }
                    b.set(i);
                }
                renumbered.add(b);
            }
            ReadOnce.Result ro = ReadOnce.test(Dnf.of(vars, renumbered), terms.size());
            if (ro.verdict() == ReadOnce.Verdict.READ_ONCE) {
                Map<Triple, Double> prob = new HashMap<>();
                local.forEach((global, i) -> prob.put(vars.get(i), p[global]));
                return logPair(ro.formula(), prob)[1];
            }
        }
        return eval(terms);
    }

    /** {ln Pr(true), ln Pr(false)} of a read-once formula. */
    static double[] logPair(ReadOnce.Formula f, Map<Triple, Double> p) {
        switch (f.kind()) {
            case VAR: {
                double x = p.get(f.variable());
                return new double[] {Math.log(x), Math.log1p(-x)};
            }
            case AND: {
                double lt = 0.0;
                double lf = Double.NEGATIVE_INFINITY;
                for (ReadOnce.Formula c : f.children()) {
                    double[] k = logPair(c, p);
                    lf = logAddExp(lf, lt + k[1]);
                    lt += k[0];
                }
                return new double[] {lt, lf};
            }
            default: {
                double lf = 0.0;
                double lt = Double.NEGATIVE_INFINITY;
                for (ReadOnce.Formula c : f.children()) {
                    double[] k = logPair(c, p);
                    lt = logAddExp(lt, lf + k[0]);
                    lf += k[1];
                }
                return new double[] {lt, lf};
            }
        }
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
                return Double.NEGATIVE_INFINITY;
            }
        }
        if (terms.size() == 1) {
            return logFalseTerm(terms.get(0));
        }
        Double hit = memo.get(terms);
        if (hit != null) {
            return hit;
        }
        List<List<BitSet>> comps = components(terms);
        double r;
        if (comps.size() > 1) {
            r = 0.0;
            for (List<BitSet> c : comps) {
                r += eval(c);
            }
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
            r = logAddExp(Math.log(p[v]) + eval(LineageDnf.minimize(hi)), Math.log1p(-p[v]) + eval(lo));
        }
        memo.put(terms, r);
        return r;
    }

    /** ln Pr(not all variables of the term hold), from the sum of the first variable that fails. */
    private double logFalseTerm(BitSet t) {
        double all = 1.0;
        for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
            all *= p[v];
        }
        if (all <= 0.5) {
            return Math.log1p(-all);
        }
        double q = 0.0;
        double before = 1.0;
        for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
            q += before * (1.0 - p[v]);
            before *= p[v];
        }
        return Math.log(q);
    }

    /** ln(e^a + e^b), exact where one of them is -infinity. */
    public static double logAddExp(double a, double b) {
        if (a == Double.NEGATIVE_INFINITY) {
            return b;
        }
        if (b == Double.NEGATIVE_INFINITY) {
            return a;
        }
        double m = Math.max(a, b);
        return m + Math.log1p(Math.exp(Math.min(a, b) - m));
    }

    private static int variables(List<BitSet> terms) {
        BitSet all = new BitSet();
        for (BitSet t : terms) {
            all.or(t);
        }
        return all.cardinality();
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

    /** Variable-disjoint groups of terms, by union-find over the first term of each variable. */
    static List<List<BitSet>> components(List<BitSet> terms) {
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
        Map<Integer, List<BitSet>> groups = new LinkedHashMap<>();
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
