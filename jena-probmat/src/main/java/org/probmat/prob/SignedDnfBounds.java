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

/** Interval evaluation of a positive DNF conjoined with the negation of another DNF. */
public final class SignedDnfBounds {
    private record State(List<BitSet> positive, List<BitSet> forbidden) {}
    private final double[] p;
    private final long budget;
    private long steps;
    private final Map<State, LogBounds> memo = new HashMap<>();
    private final Map<List<BitSet>, LogBounds> falseMemo = new HashMap<>();

    private SignedDnfBounds(double[] p, long budget) {
        this.p = p;
        this.budget = budget;
    }

    public static LogBounds falseProbability(Dnf d, ToDoubleFunction<Triple> probability, long budget) {
        SignedDnfBounds evaluator = new SignedDnfBounds(d.variables().stream().mapToDouble(probability).toArray(), budget);
        Map<Triple, Integer> index = new LinkedHashMap<>();
        d.variables().forEach(t -> index.put(t, index.size()));
        return evaluator.falsity(evaluator.remap(d, index));
    }

    public static LogBounds joint(Dnf positive, Dnf forbidden, ToDoubleFunction<Triple> probability, long budget) {
        Map<Triple, Integer> index = new LinkedHashMap<>();
        positive.variables().forEach(t -> index.computeIfAbsent(t, k -> index.size()));
        forbidden.variables().forEach(t -> index.computeIfAbsent(t, k -> index.size()));
        SignedDnfBounds evaluator = new SignedDnfBounds(index.keySet().stream().mapToDouble(probability).toArray(), budget);
        return evaluator.eval(evaluator.remap(positive, index), evaluator.remap(forbidden, index));
    }

    private List<BitSet> remap(Dnf d, Map<Triple, Integer> index) {
        List<BitSet> result = new ArrayList<>();
        for (BitSet term : d.terms()) {
            BitSet mapped = new BitSet();
            boolean impossible = false;
            for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
                int i = index.get(d.variables().get(v));
                impossible |= p[i] == 0.0;
                if (p[i] < 1.0) mapped.set(i);
            }
            if (!impossible) result.add(mapped);
        }
        return LineageDnf.minimize(result);
    }

    private LogBounds truth(BitSet term) {
        LogBounds result = LogBounds.ONE;
        for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
            result = result.multiply(LogBounds.probability(p[v]));
        }
        return result;
    }

    private LogBounds falseTerm(BitSet term) {
        LogBounds before = LogBounds.ONE;
        LogBounds result = LogBounds.ZERO;
        for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
            LogBounds absent = LogBounds.interval(Probability.down(1.0 - p[v]), Probability.up(1.0 - p[v]));
            result = result.add(before.multiply(absent));
            before = before.multiply(LogBounds.probability(p[v]));
        }
        return result;
    }

    private LogBounds falsity(List<BitSet> terms) {
        EvaluationDeadline.check();
        if (terms.isEmpty()) return LogBounds.ONE;
        if (terms.stream().anyMatch(BitSet::isEmpty)) return LogBounds.ZERO;
        if (terms.size() == 1) return falseTerm(terms.get(0));
        LogBounds hit = falseMemo.get(terms);
        if (hit != null) return hit;
        List<List<BitSet>> components = LogDnf.components(terms);
        LogBounds result = LogBounds.ONE;
        if (components.size() > 1) {
            for (List<BitSet> component : components) result = result.multiply(falsity(component));
        } else if (steps++ >= budget) {
            Estimate bounds = DnfBounds.bounds(terms, p, 0);
            result = LogBounds.interval(Probability.down(1.0 - bounds.upper()), Probability.up(1.0 - bounds.lower()));
        } else {
            int v = variable(terms);
            result = branch(v, falsity(restrict(terms, v, true)), falsity(restrict(terms, v, false)));
        }
        falseMemo.put(terms, result);
        return result;
    }

    private LogBounds eval(List<BitSet> positive, List<BitSet> forbidden) {
        EvaluationDeadline.check();
        if (positive.isEmpty() || forbidden.stream().anyMatch(BitSet::isEmpty)) return LogBounds.ZERO;
        if (positive.stream().anyMatch(BitSet::isEmpty)) return falsity(forbidden);
        State state = new State(positive, forbidden);
        LogBounds hit = memo.get(state);
        if (hit != null) return hit;
        LogBounds result;
        if (positive.size() == 1) {
            BitSet forced = positive.get(0);
            List<BitSet> remaining = new ArrayList<>();
            for (BitSet term : forbidden) {
                BitSet rest = (BitSet) term.clone();
                rest.andNot(forced);
                remaining.add(rest);
            }
            result = truth(forced).multiply(falsity(LineageDnf.minimize(remaining)));
        } else if (steps++ >= budget) {
            Estimate bounds = DnfBounds.bounds(positive, p, 0);
            result = LogBounds.interval(0.0, bounds.upper());
        } else {
            int v = variable(positive);
            result = branch(v, eval(restrict(positive, v, true), restrict(forbidden, v, true)),
                    eval(restrict(positive, v, false), restrict(forbidden, v, false)));
        }
        memo.put(state, result);
        return result;
    }

    private LogBounds branch(int v, LogBounds on, LogBounds off) {
        return LogBounds.probability(p[v]).multiply(on).add(
                LogBounds.interval(Probability.down(1.0 - p[v]), Probability.up(1.0 - p[v])).multiply(off));
    }

    private static int variable(List<BitSet> terms) {
        Map<Integer, Integer> counts = new LinkedHashMap<>();
        terms.forEach(t -> t.stream().forEach(v -> counts.merge(v, 1, Integer::sum)));
        return counts.entrySet().stream().max(Map.Entry.comparingByValue()).orElseThrow().getKey();
    }

    private static List<BitSet> restrict(List<BitSet> terms, int v, boolean on) {
        List<BitSet> result = new ArrayList<>();
        for (BitSet term : terms) {
            if (!on && term.get(v)) continue;
            BitSet rest = (BitSet) term.clone();
            rest.clear(v);
            result.add(rest);
        }
        return LineageDnf.minimize(result);
    }
}
