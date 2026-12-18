package org.probmat.lineage;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Predicate;

import org.apache.jena.graph.Triple;

/**
 * A dense fixpoint with the semantics of {@link LineageDnf}: dense bit sets over all variables, every
 * triple recomputed in every pass. The reference of {@link TestSparseLineageDnf}.
 * <p>
 * The minimal DNF of the lineage of every recorded triple, as the least fixpoint of
 * lin(t) = [t asserted] t or the disjunction, over the recorded derivations of t, of the conjunction of the lineages
 * of the body triples. Unlike {@link LineageDag}, the fixpoint also expands cycles through derivations with several
 * body triples, such as {@code Faulty(x) <- dependsOn(x,y), Faulty(y)} on a cycle of dependsOn. A triple that is
 * neither asserted nor recorded, such as a closure pair that the transitive module injected, takes its DNF from the
 * external provider, which may return null for an unknown triple.
 * <p>
 * The variables are the asserted triples. The fixpoint terminates because the DNFs only grow in a finite lattice.
 */
final class DenseLineageDnf {
    private final List<Triple> variables = new ArrayList<>();
    private final Map<Triple, Integer> variableIndex = new HashMap<>();
    private final Map<Integer, List<BitSet>> dnf = new HashMap<>();
    private final TripleDictionary dictionary;
    private final int cap;
    private boolean[] incomplete;
    private int capped;

    private DenseLineageDnf(TripleDictionary dictionary, int cap) {
        this.dictionary = dictionary;
        this.cap = cap;
    }

    /**
     * @param asserted the triples of the base graph
     * @param external the DNF of a triple that is neither asserted nor recorded, over asserted triples, or null
     * @param cap the largest number of terms of a DNF
     */
    static DenseLineageDnf build(LineageRecorder recorder, Predicate<Triple> asserted,
                                   Function<Triple, Set<Set<Triple>>> external, int cap) {
        return build(recorder, asserted, external, t -> false, cap);
    }

    /**
     * @param externalOnly triples whose DNF comes from the external provider alone, even when they are asserted or
     *                     recorded, such as the triples of a transitive property, whose closure derivations the
     *                     recorder never sees
     */
    static DenseLineageDnf build(LineageRecorder recorder, Predicate<Triple> asserted,
                                   Function<Triple, Set<Set<Triple>>> external, Predicate<Triple> externalOnly, int cap) {
        DenseLineageDnf out = new DenseLineageDnf(recorder.dictionary(), cap);
        out.fixpoint(recorder.log(), asserted, external, externalOnly);
        return out;
    }

    private int variable(Triple t) {
        return variableIndex.computeIfAbsent(t, k -> {
            variables.add(k);
            return variables.size() - 1;
        });
    }

    private void fixpoint(DerivationLog log, Predicate<Triple> asserted, Function<Triple, Set<Set<Triple>>> external,
                          Predicate<Triple> externalOnly) {
        int n = dictionary.size();
        incomplete = new boolean[n];
        boolean[] fixed = new boolean[n];
        for (int t = 0; t < n; t++) {
            Triple tr = dictionary.triple(t);
            List<BitSet> init = new ArrayList<>();
            fixed[t] = externalOnly.test(tr);
            if (asserted.test(tr) && !fixed[t]) {
                BitSet b = new BitSet();
                b.set(variable(tr));
                init.add(b);
            } else if (fixed[t] || log.derivationCount(t) == 0) {
                Set<Set<Triple>> ext = external == null ? null : external.apply(tr);
                if (ext == null) {
                    incomplete[t] = true;
                } else {
                    for (Set<Triple> clause : ext) {
                        BitSet b = new BitSet();
                        for (Triple v : clause) {
                            b.set(variable(v));
                        }
                        init.add(b);
                    }
                }
            }
            dnf.put(t, minimize(init));
        }
        spreadIncompleteness(log, fixed);
        boolean changed = true;
        while (changed) {
            changed = false;
            for (int t = 0; t < n; t++) {
                if (fixed[t] || incomplete[t]) {
                    continue;
                }
                List<BitSet> current = dnf.get(t);
                List<BitSet> all = new ArrayList<>(current);
                for (int k = 0; k < log.derivationCount(t); k++) {
                    int pos = log.derivation(t, k);
                    List<BitSet> acc = List.of(new BitSet());
                    for (int i = 0; i < log.bodyLengthAt(pos) && !acc.isEmpty(); i++) {
                        List<BitSet> body = dnf.get(log.bodyAt(pos, i));
                        List<BitSet> next = new ArrayList<>();
                        for (BitSet a : acc) {
                            for (BitSet b : body) {
                                BitSet u = (BitSet) a.clone();
                                u.or(b);
                                next.add(u);
                            }
                        }
                        acc = minimize(next);
                    }
                    all.addAll(acc);
                }
                List<BitSet> updated = minimize(all);
                if (updated.size() > cap) {
                    incomplete[t] = true;
                    capped++;
                    changed = true;
                    continue;
                }
                if (!sameTerms(updated, current)) {
                    dnf.put(t, updated);
                    changed = true;
                }
            }
        }
        spreadIncompleteness(log, fixed);
    }

    /** A triple with a derivation whose body contains an incomplete triple is incomplete itself. */
    private void spreadIncompleteness(DerivationLog log, boolean[] fixed) {
        int n = dictionary.size();
        boolean spread = true;
        while (spread) {
            spread = false;
            for (int t = 0; t < n; t++) {
                if (incomplete[t] || fixed[t]) {
                    continue;
                }
                for (int k = 0; k < log.derivationCount(t) && !incomplete[t]; k++) {
                    int pos = log.derivation(t, k);
                    for (int i = 0; i < log.bodyLengthAt(pos); i++) {
                        if (incomplete[log.bodyAt(pos, i)]) {
                            incomplete[t] = true;
                            spread = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    /** The number of triples whose DNF exceeded the cap; they and the triples that depend on them are incomplete. */
    public int capped() {
        return capped;
    }

    private static boolean sameTerms(List<BitSet> a, List<BitSet> b) {
        return a.size() == b.size() && new LinkedHashSet<>(a).equals(new LinkedHashSet<>(b));
    }

    /** Remove duplicate terms and terms that contain another term. */
    public static List<BitSet> minimize(List<BitSet> terms) {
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
            }
        }
        return keep;
    }

    /** True if the triple was recorded or asserted. */
    public boolean covers(Triple t) {
        return dictionary.lookup(t) >= 0;
    }

    /**
     * False if the DNF of the triple depends on a triple that is neither asserted, nor recorded, nor known to the
     * external provider, or if it or a triple below it exceeded the cap; such a DNF is only a lower bound of the
     * lineage.
     */
    public boolean isComplete(Triple t) {
        int id = dictionary.lookup(t);
        return id >= 0 && !incomplete[id];
    }

    /** The terms of the minimal DNF, each a set of variable indices; empty if the triple is unknown. */
    public List<BitSet> terms(Triple t) {
        int id = dictionary.lookup(t);
        return id < 0 ? List.of() : dnf.get(id);
    }

    /** The minimal DNF as sets of asserted triples. */
    public Set<Set<Triple>> clauses(Triple t) {
        Set<Set<Triple>> out = new LinkedHashSet<>();
        for (BitSet b : terms(t)) {
            Set<Triple> c = new LinkedHashSet<>();
            b.stream().forEach(i -> c.add(variables.get(i)));
            out.add(c);
        }
        return out;
    }

    /** The variables, indexed as in {@link #terms}. */
    public List<Triple> variables() {
        return variables;
    }
}
