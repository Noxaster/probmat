package org.probmat.prob;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.probmat.lineage.LineageDag;

/**
 * The minimal DNF of a lineage node: its prime implicants, each a set of variable indices.
 * Leaves and references are the variables. The expansion stops when a node would exceed the cap.
 */
public final class Dnf {
    private final List<Triple> variables;
    private final List<BitSet> terms;

    private Dnf(List<Triple> variables, List<BitSet> terms) {
        this.variables = variables;
        this.terms = terms;
    }

    /** A DNF given by its terms over the variables; the terms are minimized. */
    public static Dnf of(List<Triple> variables, List<BitSet> terms) {
        return new Dnf(List.copyOf(variables), minimize(terms, Integer.MAX_VALUE - 1));
    }

    /** The minimal DNF of the node, or null if some intermediate DNF has more than cap terms. */
    public static Dnf of(LineageDag dag, int node, int cap) {
        Set<Triple> vs = new LinkedHashSet<>(dag.leaves(node));
        vs.addAll(dag.references(node));
        List<Triple> variables = new ArrayList<>(vs);
        Map<Triple, Integer> index = new HashMap<>();
        for (int i = 0; i < variables.size(); i++) {
            index.put(variables.get(i), i);
        }
        Map<Integer, List<BitSet>> memo = new HashMap<>();
        List<BitSet> terms = expand(dag, node, index, memo, cap);
        return terms == null ? null : new Dnf(variables, terms);
    }

    private static List<BitSet> expand(LineageDag dag, int node, Map<Triple, Integer> index,
                                       Map<Integer, List<BitSet>> memo, int cap) {
        if (memo.containsKey(node)) {
            return memo.get(node);
        }
        List<BitSet> out;
        int kind = dag.kind(node);
        if (kind == LineageDag.LEAF || kind == LineageDag.REF) {
            BitSet b = new BitSet();
            b.set(index.get(dag.triple(node)));
            out = List.of(b);
        } else if (kind == LineageDag.OR) {
            List<BitSet> all = new ArrayList<>();
            for (int c : dag.children(node)) {
                List<BitSet> sub = expand(dag, c, index, memo, cap);
                if (sub == null) {
                    return null;
                }
                all.addAll(sub);
            }
            out = minimize(all, cap);
        } else {
            List<BitSet> acc = List.of(new BitSet());
            for (int c : dag.children(node)) {
                List<BitSet> sub = expand(dag, c, index, memo, cap);
                if (sub == null || (long) acc.size() * sub.size() > (long) cap * 16) {
                    return null;
                }
                List<BitSet> next = new ArrayList<>();
                for (BitSet a : acc) {
                    for (BitSet b : sub) {
                        BitSet u = (BitSet) a.clone();
                        u.or(b);
                        next.add(u);
                    }
                }
                acc = minimize(next, cap);
                if (acc == null) {
                    return null;
                }
            }
            out = acc;
        }
        if (out != null && out.size() > cap) {
            out = null;
        }
        memo.put(node, out);
        return out;
    }

    /** Remove duplicate terms and terms that contain another term. */
    static List<BitSet> minimize(List<BitSet> terms, int cap) {
        List<BitSet> sorted = new ArrayList<>(new LinkedHashSet<>(terms));
        sorted.sort(Comparator.comparingInt(BitSet::cardinality));
        List<BitSet> keep = new ArrayList<>();
        for (BitSet t : sorted) {
            boolean absorbed = false;
            for (BitSet k : keep) {
                BitSet c = (BitSet) k.clone();
                c.andNot(t);
                if (c.isEmpty()) {
                    absorbed = true;
                    break;
                }
            }
            if (!absorbed) {
                keep.add(t);
                if (keep.size() > cap) {
                    return null;
                }
            }
        }
        return keep;
    }

    public List<Triple> variables() {
        return variables;
    }

    public List<BitSet> terms() {
        return terms;
    }

    @Override
    public String toString() {
        StringBuilder sb = new StringBuilder();
        for (BitSet t : terms) {
            if (sb.length() > 0) {
                sb.append(" | ");
            }
            sb.append(Arrays.toString(t.stream().toArray()));
        }
        return sb.toString();
    }
}
