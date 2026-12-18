package org.probmat.prob;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.Map;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Triple;

/** Positive WMC encoding of a query and an optional consistency condition. */
public final class LineageCnf {
    private final WeightedCnf cnf = new WeightedCnf();
    private final Map<Triple, Integer> variables = new HashMap<>();
    private final ToDoubleFunction<Triple> probability;

    private LineageCnf(ToDoubleFunction<Triple> probability) { this.probability = probability; }

    /** Count positive AND NOT negative; null omits that condition. Auxiliaries have unique extensions. */
    public static WeightedCnf conjunction(Dnf positive, Dnf negative, ToDoubleFunction<Triple> probability) {
        LineageCnf encoding = new LineageCnf(probability);
        if (positive != null) encoding.cnf.clause(encoding.expression(positive));
        if (negative != null) encoding.cnf.clause(-encoding.expression(negative));
        return encoding.cnf;
    }

    private int expression(Dnf dnf) {
        int root = cnf.variable();
        var terms = new ArrayList<Integer>();
        for (var term : dnf.terms()) {
            int conjunction = cnf.variable();
            terms.add(conjunction);
            int[] reverse = new int[term.cardinality() + 1];
            reverse[0] = conjunction;
            int position = 1;
            for (int i = term.nextSetBit(0); i >= 0; i = term.nextSetBit(i + 1)) {
                Triple event = dnf.variables().get(i);
                int variable = variables.computeIfAbsent(event, t -> cnf.variable(probability.applyAsDouble(t)));
                cnf.clause(-conjunction, variable);
                reverse[position++] = -variable;
            }
            cnf.clause(reverse);
            cnf.clause(-conjunction, root);
        }
        int[] disjunction = new int[terms.size() + 1];
        disjunction[0] = -root;
        for (int i = 0; i < terms.size(); i++) disjunction[i + 1] = terms.get(i);
        cnf.clause(disjunction);
        return root;
    }
}
