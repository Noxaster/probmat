package org.probmat.prob;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Triple;
import org.probmat.lineage.LineageDag;

/**
 * Exact probabilities by summing over all possible worlds of the leaves and references below the
 * given nodes. Exponential in the number of such triples; it is the reference implementation that
 * the tests compare the other evaluators with.
 */
public final class Worlds {
    public static final int MAX_VARIABLES = 24;

    private Worlds() {}

    /** Pr(node). */
    public static double probability(LineageDag dag, int node, ToDoubleFunction<Triple> p) {
        return sum(dag, new int[] {node}, p, v -> v[0]);
    }

    /** Pr(not bottom), the probability that the world is consistent. */
    public static double consistency(LineageDag dag, int bottom, ToDoubleFunction<Triple> p) {
        return sum(dag, new int[] {bottom}, p, v -> !v[0]);
    }

    /** Pr(node | not bottom). */
    public static double conditional(LineageDag dag, int node, int bottom, ToDoubleFunction<Triple> p) {
        double joint = sum(dag, new int[] {node, bottom}, p, v -> v[0] && !v[1]);
        return joint / consistency(dag, bottom, p);
    }

    private interface Event {
        boolean holds(boolean[] values);
    }

    private static double sum(LineageDag dag, int[] nodes, ToDoubleFunction<Triple> p, Event event) {
        Set<Triple> vars = new LinkedHashSet<>();
        for (int n : nodes) {
            vars.addAll(dag.leaves(n));
            vars.addAll(dag.references(n));
        }
        if (vars.size() > MAX_VARIABLES) {
            throw new IllegalArgumentException(vars.size() + " variables, at most " + MAX_VARIABLES);
        }
        List<Triple> list = new ArrayList<>(vars);
        Map<Triple, Integer> bit = new HashMap<>();
        double[] prob = new double[list.size()];
        for (int i = 0; i < list.size(); i++) {
            bit.put(list.get(i), i);
            prob[i] = p.applyAsDouble(list.get(i));
        }
        double total = 0;
        boolean[] values = new boolean[nodes.length];
        for (long mask = 0; mask < (1L << list.size()); mask++) {
            double weight = 1;
            for (int i = 0; i < list.size(); i++) {
                weight *= ((mask >>> i) & 1) != 0 ? prob[i] : 1 - prob[i];
            }
            if (weight == 0) {
                continue;
            }
            final long m = mask;
            for (int k = 0; k < nodes.length; k++) {
                values[k] = dag.eval(nodes[k], t -> {
                    Integer b = bit.get(t);
                    return b != null && ((m >>> b) & 1) != 0;
                });
            }
            if (event.holds(values)) {
                total += weight;
            }
        }
        return total;
    }
}
