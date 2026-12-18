package org.probmat.prob;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;
import java.util.Locale;

/**
 * A weighted CNF in the input format of the model counting competition (MCC 2021): DIMACS clauses, a
 * {@code c p weight} line for both literals of every weighted variable, and for projected counting a
 * {@code c p show} line with the projection variables. Variables are numbered from 1.
 */
public final class WeightedCnf {
    private int variables;
    private final List<int[]> clauses = new ArrayList<>();
    private final List<double[]> weights = new ArrayList<>();
    private final List<Integer> shown = new ArrayList<>();

    /** A new variable without a weight: both literals weigh 1. */
    public int variable() {
        return ++variables;
    }

    /** A new variable that is true with probability p. */
    public int variable(double p) {
        int v = variable();
        weights.add(new double[] {v, p});
        return v;
    }

    public void clause(int... literals) {
        clauses.add(literals.clone());
    }

    /** Projects the count onto the given variable (weighted projected model counting). */
    public void show(int v) {
        shown.add(v);
    }

    public int variables() {
        return variables;
    }

    public int clauses() {
        return clauses.size();
    }

    public int shown() {
        return shown.size();
    }

    public String dimacs() {
        return dimacs(!shown.isEmpty());
    }

    boolean hasEmptyClause() {
        return clauses.stream().anyMatch(c -> c.length == 0);
    }

    /** Serializes the requested mode, independently of any stored projection list. */
    String dimacs(boolean projected) {
        // d4 interprets an empty projection list as all variables.
        boolean dummy = projected && shown.isEmpty();
        StringBuilder b = new StringBuilder();
        b.append("p cnf ").append(variables + (dummy ? 1 : 0)).append(' ')
                .append(clauses.size() + (dummy ? 1 : 0)).append('\n');
        if (projected) {
            b.append("c p show");
            for (int v : shown) {
                b.append(' ').append(v);
            }
            if (dummy) {
                b.append(' ').append(variables + 1);
            }
            b.append(" 0\n");
        }
        if (dummy) {
            b.append("c p weight ").append(variables + 1).append(" 1 0\n");
            b.append("c p weight ").append(-(variables + 1)).append(" 0 0\n");
            b.append(variables + 1).append(" 0\n");
        }
        for (double[] w : weights) {
            int v = (int) w[0];
            b.append("c p weight ").append(v).append(' ').append(number(w[1])).append(" 0\n");
            b.append("c p weight ").append(-v).append(' ').append(number(1.0 - w[1])).append(" 0\n");
        }
        for (int[] c : clauses) {
            for (int l : c) {
                b.append(l).append(' ');
            }
            b.append("0\n");
        }
        return b.toString();
    }

    private static String number(double x) {
        return String.format(Locale.ROOT, "%.17g", x);
    }

    /**
     * The CNF of the negation of a monotone DNF: one clause of negated variables per term. Variables with probability
     * 1 are left out of the clauses, terms with a variable of probability 0 are dropped, and only the variables that
     * occur are declared, so Pr(DNF) = 1 - WMC of this CNF.
     */
    public static WeightedCnf negatedDnf(List<BitSet> terms, double[] p) {
        WeightedCnf cnf = new WeightedCnf();
        int[] var = new int[p.length];
        for (BitSet t : terms) {
            boolean impossible = false;
            for (int x = t.nextSetBit(0); x >= 0; x = t.nextSetBit(x + 1)) {
                impossible |= p[x] <= 0.0;
            }
            if (impossible) {
                continue;
            }
            List<Integer> lits = new ArrayList<>();
            for (int x = t.nextSetBit(0); x >= 0; x = t.nextSetBit(x + 1)) {
                if (p[x] >= 1.0) {
                    continue;
                }
                if (var[x] == 0) {
                    var[x] = cnf.variable(p[x]);
                }
                lits.add(-var[x]);
            }
            cnf.clause(lits.stream().mapToInt(Integer::intValue).toArray());
        }
        return cnf;
    }
}
