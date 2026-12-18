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

/** Log probability that one DNF is true and another is false, without subtracting nearly equal probabilities. */
public final class JointDnf {
    private record State(List<BitSet> positive, List<BitSet> forbidden) {}

    private final List<Triple> variables;
    private final ToDoubleFunction<Triple> probability;
    private final double[] p;
    private final long budget;
    private long steps;
    private final Map<State, Double> memo = new HashMap<>();
    private final Map<List<BitSet>, Double> falseMemo = new HashMap<>();

    private JointDnf(List<Triple> variables, ToDoubleFunction<Triple> probability, long budget) {
        this.variables = variables;
        this.probability = probability;
        this.budget = budget;
        this.p = variables.stream().mapToDouble(probability).toArray();
    }

    public static double logProbability(Dnf positive, Dnf forbidden, ToDoubleFunction<Triple> probability) {
        return logProbability(positive, forbidden, probability, ExactDnf.DEFAULT_BUDGET);
    }

    public static double logProbability(Dnf positive, Dnf forbidden, ToDoubleFunction<Triple> probability, long budget) {
        Map<Triple, Integer> index = new LinkedHashMap<>();
        positive.variables().forEach(t -> index.computeIfAbsent(t, k -> index.size()));
        forbidden.variables().forEach(t -> index.computeIfAbsent(t, k -> index.size()));
        JointDnf eval = new JointDnf(new ArrayList<>(index.keySet()), probability, budget);
        return eval.eval(eval.remap(positive, index), eval.remap(forbidden, index));
    }

    private List<BitSet> remap(Dnf dnf, Map<Triple, Integer> index) {
        List<BitSet> terms = new ArrayList<>();
        for (BitSet term : dnf.terms()) {
            BitSet mapped = new BitSet();
            boolean impossible = false;
            for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
                int i = index.get(dnf.variables().get(v));
                impossible |= p[i] == 0.0;
                if (p[i] < 1.0) {
                    mapped.set(i);
                }
            }
            if (!impossible) {
                terms.add(mapped);
            }
        }
        return LineageDnf.minimize(terms);
    }

    private double logFalse(List<BitSet> terms) {
        if (terms.isEmpty()) {
            return 0.0;
        }
        if (terms.size() == 1) {
            double lt = logTrueTerm(terms.get(0));
            return lt < -Math.log(2.0) ? Math.log1p(-Math.exp(lt)) : Math.log(-Math.expm1(lt));
        }
        return falseMemo.computeIfAbsent(terms,
                key -> LogDnf.logFalse(Dnf.of(variables, key), probability, budget));
    }

    private double logTrueTerm(BitSet term) {
        double result = 0.0;
        for (int v = term.nextSetBit(0); v >= 0; v = term.nextSetBit(v + 1)) {
            result += Math.log(p[v]);
        }
        return result;
    }

    private static BitSet support(List<BitSet> terms) {
        BitSet result = new BitSet();
        terms.forEach(result::or);
        return result;
    }

    private double eval(List<BitSet> positive, List<BitSet> forbidden) {
        EvaluationDeadline.check();
        if (positive.isEmpty() || forbidden.stream().anyMatch(BitSet::isEmpty)) {
            return Double.NEGATIVE_INFINITY;
        }
        if (positive.stream().anyMatch(BitSet::isEmpty)) {
            return logFalse(forbidden);
        }
        State state = new State(positive, forbidden);
        Double hit = memo.get(state);
        if (hit != null) {
            return hit;
        }
        if (++steps > budget) {
            throw new NotComputed("joint probability exceeded " + budget + " expansion steps");
        }
        double result;
        if (positive.size() == 1) {
            BitSet forced = positive.get(0);
            double weight = logTrueTerm(forced);
            List<BitSet> remaining = new ArrayList<>();
            for (BitSet term : forbidden) {
                BitSet rest = (BitSet) term.clone();
                rest.andNot(forced);
                remaining.add(rest);
            }
            result = weight + logFalse(LineageDnf.minimize(remaining));
        } else {
            if (!support(positive).intersects(support(forbidden))) {
                List<List<BitSet>> parts = LogDnf.components(positive);
                if (parts.size() > 1) {
                    // Sum the disjoint cases in which each independent part is the first true one.
                    double any = Double.NEGATIVE_INFINITY;
                    double before = 0.0;
                    for (List<BitSet> part : parts) {
                        double lt = part.size() == 1 ? logTrueTerm(part.get(0)) : eval(part, List.of());
                        any = LogDnf.logAddExp(any, before + lt);
                        before += logFalse(part);
                    }
                    result = any + logFalse(forbidden);
                    memo.put(state, result);
                    return result;
                }
            }
            Map<Integer, Integer> counts = new HashMap<>();
            positive.forEach(t -> t.stream().forEach(v -> counts.merge(v, 1, Integer::sum)));
            int variable = counts.entrySet().stream().max(Map.Entry.comparingByValue()).orElseThrow().getKey();
            double on = Math.log(p[variable]) + eval(restrict(positive, variable, true),
                    restrict(forbidden, variable, true));
            double off = Math.log1p(-p[variable]) + eval(restrict(positive, variable, false),
                    restrict(forbidden, variable, false));
            result = LogDnf.logAddExp(on, off);
        }
        memo.put(state, result);
        return result;
    }

    private static List<BitSet> restrict(List<BitSet> terms, int variable, boolean on) {
        List<BitSet> out = new ArrayList<>();
        for (BitSet term : terms) {
            if (!on && term.get(variable)) {
                continue;
            }
            BitSet rest = (BitSet) term.clone();
            rest.clear(variable);
            out.add(rest);
        }
        return LineageDnf.minimize(out);
    }
}
