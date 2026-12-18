package org.probmat.lineage;

import java.util.ArrayList;
import java.util.Arrays;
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
 * The minimal DNF of the lineage of every recorded triple, as the least fixpoint of
 * lin(t) = [t asserted] t or the disjunction, over the recorded derivations of t, of the conjunction of the lineages
 * of the body triples. The fixpoint expands cycles through derivations with several body triples, such as
 * {@code Faulty(x) <- dependsOn(x,y), Faulty(y)} on a cycle of dependsOn, which {@link LineageDag} unrolls. A triple that is
 * neither asserted nor recorded, such as a closure pair that the transitive module injected, takes its DNF from the
 * external provider, which may return null for an unknown triple.
 * <p>
 * The variables are the asserted triples. The fixpoint terminates because the DNFs only grow in a finite lattice.
 * <p>
 * A term is a sorted array of variable indices ({@link SparseTerms}), so a DNF costs memory in proportion to the
 * variables it mentions, and terms are shared between DNFs. The fixpoint visits the triples bodies first (the strongly
 * connected components of the head-to-body graph, each after the components it depends on), pass after pass, and skips
 * a triple when no body triple of its derivations changed since its last visit: that visit would give the same terms.
 * A derivation multiplies its body DNFs smallest first, and a partial term that already contains a single-literal term
 * of the next factor is kept as it is, since it absorbs every other extension. None of this changes a complete DNF: for
 * every triple that is complete both here and in the plain fixpoint that recomputes every triple in every pass, the
 * two DNFs have the same terms, possibly in another order. The visiting order decides which DNFs grow beyond the cap
 * or the expansion budget on the way; the partial DNF of a triple that does is a sound lower bound.
 */
public final class LineageDnf {
    private final List<Triple> variables = new ArrayList<>();
    private final Map<Triple, Integer> variableIndex = new HashMap<>();
    private final TripleDictionary dictionary;
    private final int cap;
    private final long maxWork;
    private final long maxBytes;
    private final SparseTerms ops = new SparseTerms();
    private int[][][] dnf;
    private boolean[] incomplete;
    private int capped;
    private int resourceLimited;
    private long visits;
    private long skipped;
    private int passes;

    private LineageDnf(TripleDictionary dictionary, int cap) {
        this.dictionary = dictionary;
        this.cap = cap;
        this.maxWork = Long.getLong("probmat.lineageMaxWork", 1_000_000L);
        this.maxBytes = Math.min(Long.getLong("probmat.lineageMaxBytes", 64L << 20),
                Runtime.getRuntime().maxMemory() / 8);
        if (maxWork <= 0 || maxBytes <= 0) {
            throw new IllegalArgumentException("lineage expansion budgets must be positive");
        }
    }

    /** Conservative allocation and candidate budgets for one triple's update. */
    private final class ExpansionBudget {
        private long work = maxWork;
        private long bytes = maxBytes;

        boolean reserve(long count, long bytesPerTerm) {
            if (count > Integer.MAX_VALUE - 8L || count > work || count > bytes / bytesPerTerm) {
                return false;
            }
            work -= count;
            bytes -= count * bytesPerTerm;
            return true;
        }

        boolean product(List<int[]> left, int[][] right) {
            int leftWidth = 0;
            int rightWidth = 0;
            for (int[] term : left) {
                leftWidth = Math.max(leftWidth, term.length);
            }
            for (int[] term : right) {
                rightWidth = Math.max(rightWidth, term.length);
            }
            // Include array headers, list references and minimization scratch space.
            return reserve((long) left.size() * right.length, 64 + 4L * (leftWidth + (long) rightWidth));
        }
    }

    private void resourceLimit(int triple) {
        incomplete[triple] = true;
        capped++;
        resourceLimited++;
    }

    /**
     * @param asserted the triples of the base graph
     * @param external the DNF of a triple that is neither asserted nor recorded, over asserted triples, or null
     * @param cap the largest number of terms of a DNF
     */
    public static LineageDnf build(LineageRecorder recorder, Predicate<Triple> asserted,
                                   Function<Triple, Set<Set<Triple>>> external, int cap) {
        return build(recorder, asserted, external, t -> false, cap);
    }

    /**
     * @param externalOnly triples whose DNF comes from the external provider alone, even when they are asserted or
     *                     recorded, such as the triples of a transitive property, whose closure derivations the
     *                     recorder never sees
     */
    public static LineageDnf build(LineageRecorder recorder, Predicate<Triple> asserted,
                                   Function<Triple, Set<Set<Triple>>> external, Predicate<Triple> externalOnly, int cap) {
        return build(recorder, asserted, external, externalOnly, cap, null);
    }

    /**
     * As {@link #build(LineageRecorder, Predicate, Function, Predicate, int)} without an external provider, restricted
     * to the triples that the given ones depend on through recorded derivations, themselves included. Nothing outside
     * this set reaches such a triple, and the variables are numbered as in the unrestricted fixpoint, so its DNF, the
     * order of its terms and its completeness are the same; the DNFs of the other triples are empty and incomplete.
     *
     * @param roots the ids of the triples whose DNFs are needed, or null for all triples
     */
    public static LineageDnf build(LineageRecorder recorder, Predicate<Triple> asserted,
                                   Function<Triple, Set<Set<Triple>>> external, Predicate<Triple> externalOnly, int cap,
                                   int[] roots) {
        return build(recorder, asserted, external, externalOnly, cap, roots, t -> false);
    }

    /** Substitute probability-one input facts by true before expanding recursive proofs. */
    public static LineageDnf build(LineageRecorder recorder, Predicate<Triple> asserted,
                                   Function<Triple, Set<Set<Triple>>> external, Predicate<Triple> externalOnly, int cap,
                                   int[] roots, Predicate<Triple> certain) {
        if (roots != null && external != null) {
            throw new IllegalArgumentException("a restricted fixpoint takes no external provider");
        }
        LineageDnf out = new LineageDnf(recorder.dictionary(), cap);
        out.fixpoint(recorder.log(), asserted, external, externalOnly, roots, certain);
        return out;
    }

    private int variable(Triple t) {
        return variableIndex.computeIfAbsent(t, k -> {
            variables.add(k);
            return variables.size() - 1;
        });
    }

    /** The triples that the roots depend on through recorded derivations, the roots included; null for all. */
    private static boolean[] closureOf(int[] roots, DerivationLog log, int n, boolean[] fixed) {
        if (roots == null) {
            return null;
        }
        boolean[] in = new boolean[n];
        int[] stack = new int[Math.max(16, roots.length)];
        int top = 0;
        for (int r : roots) {
            if (r >= 0 && r < n && !in[r]) {
                in[r] = true;
                if (top == stack.length) {
                    stack = Arrays.copyOf(stack, 2 * top);
                }
                stack[top++] = r;
            }
        }
        while (top > 0) {
            int t = stack[--top];
            if (fixed[t]) {
                continue;
            }
            for (int k = 0; k < log.derivationCount(t); k++) {
                int pos = log.derivation(t, k);
                for (int i = 0; i < log.bodyLengthAt(pos); i++) {
                    int b = log.bodyAt(pos, i);
                    if (!in[b]) {
                        in[b] = true;
                        if (top == stack.length) {
                            stack = Arrays.copyOf(stack, 2 * top);
                        }
                        stack[top++] = b;
                    }
                }
            }
        }
        return in;
    }

    private void fixpoint(DerivationLog log, Predicate<Triple> asserted, Function<Triple, Set<Set<Triple>>> external,
                          Predicate<Triple> externalOnly, int[] roots, Predicate<Triple> certain) {
        int n = dictionary.size();
        incomplete = new boolean[n];
        boolean[] fixed = new boolean[n];
        dnf = new int[n][][];
        for (int t = 0; t < n; t++) {
            fixed[t] = externalOnly.test(dictionary.triple(t)) || certain.test(dictionary.triple(t));
        }
        boolean[] in = closureOf(roots, log, n, fixed);
        int[] buffer = new int[8];
        for (int t = 0; t < n; t++) {
            Triple tr = dictionary.triple(t);
            boolean isAsserted = asserted.test(tr) && !fixed[t];
            if (in != null && !in[t]) {
                if (isAsserted) {
                    variable(tr);
                }
                dnf[t] = SparseTerms.NONE;
                incomplete[t] = true;
                continue;
            }
            List<int[]> init = new ArrayList<>(1);
            if (certain.test(tr)) {
                init.add(new int[0]);
            } else if (isAsserted) {
                init.add(new int[] {variable(tr)});
            } else if (fixed[t] || log.derivationCount(t) == 0) {
                Set<Set<Triple>> ext = external == null ? null : external.apply(tr);
                if (ext == null) {
                    incomplete[t] = true;
                } else {
                    ExpansionBudget budget = new ExpansionBudget();
                    for (Set<Triple> clause : ext) {
                        if (!budget.reserve(1, 64 + 4L * clause.size())) {
                            resourceLimit(t);
                            break;
                        }
                        if (buffer.length < clause.size()) {
                            buffer = new int[clause.size()];
                        }
                        int k = 0;
                        for (Triple v : clause) {
                            buffer[k++] = variable(v);
                        }
                        init.add(SparseTerms.of(buffer, k));
                    }
                }
            }
            ops.ensureVariables(variables.size());
            dnf[t] = ops.minimize(init);
        }
        ops.ensureVariables(variables.size());
        spreadIncompleteness(log, fixed, in);
        int[] visitOrder = bodiesFirst(log, n);
        long step = 0;
        long[] computedAt = new long[n];
        long[] changedAt = new long[n];
        Arrays.fill(computedAt, -1);
        Arrays.fill(changedAt, -1);
        boolean changed = true;
        while (changed) {
            org.probmat.prob.EvaluationDeadline.check();
            changed = false;
            passes++;
            for (int oi = 0; oi < n; oi++) {
                int t = visitOrder[oi];
                if (fixed[t] || incomplete[t] || (in != null && !in[t])) {
                    continue;
                }
                if (computedAt[t] >= 0 && !bodyChangedSince(log, t, computedAt[t], changedAt)) {
                    skipped++;
                    continue;
                }
                long now = ++step;
                computedAt[t] = now;
                visits++;
                int[][] current = dnf[t];
                ExpansionBudget budget = new ExpansionBudget();
                if (!budget.reserve(current.length, 64)) {
                    resourceLimit(t);
                    changed = true;
                    continue;
                }
                List<int[]> all = new ArrayList<>(Arrays.asList(current));
                boolean limited = false;
                derivations:
                for (int k = 0; k < log.derivationCount(t); k++) {
                    org.probmat.prob.EvaluationDeadline.check();
                    int pos = log.derivation(t, k);
                    List<int[]> acc = List.of(SparseTerms.EMPTY);
                    int[] order = new int[log.bodyLengthAt(pos)];
                    for (int i = 0; i < order.length; i++) order[i] = log.bodyAt(pos, i);
                    // The conjunction does not depend on the order of its factors: multiply the smallest DNFs first, so
                    // that a single-literal term shared with a later factor absorbs the partial products early.
                    final int[][][] d = dnf;
                    Integer[] boxed = Arrays.stream(order).boxed().toArray(Integer[]::new);
                    Arrays.sort(boxed, Comparator.comparingInt(x -> d[x].length));
                    for (int i = 0; i < order.length; i++) order[i] = boxed[i];
                    for (int i = 0; i < order.length && !acc.isEmpty(); i++) {
                        int[][] body = dnf[order[i]];
                        if (!budget.product(acc, body)) {
                            limited = true;
                            break derivations;
                        }
                        List<int[]> next = new ArrayList<>((int) Math.min(1 << 20, (long) acc.size() * body.length));
                        int ns = 0;
                        boolean bodyTrue = false;
                        for (int[] b : body) {
                            if (b.length == 0) bodyTrue = true;
                            else if (b.length == 1) ns++;
                        }
                        int[] singles = new int[ns];
                        ns = 0;
                        for (int[] b : body) {
                            if (b.length == 1) singles[ns++] = b[0];
                        }
                        Arrays.sort(singles);
                        for (int[] a : acc) {
                            if (bodyTrue || containsAny(a, singles)) {
                                // a factor term contained in a gives a itself, which absorbs every other extension of a
                                next.add(a);
                                continue;
                            }
                            for (int[] b : body) {
                                org.probmat.prob.EvaluationDeadline.check();
                                next.add(SparseTerms.union(a, b));
                            }
                        }
                        acc = Arrays.asList(ops.minimize(next));
                    }
                    if (!budget.reserve(acc.size(), 64)) {
                        limited = true;
                        break;
                    }
                    all.addAll(acc);
                }
                if (limited) {
                    resourceLimit(t);
                    changed = true;
                    continue;
                }
                int[][] updated = ops.minimize(all);
                if (updated.length > cap) {
                    incomplete[t] = true;
                    capped++;
                    changed = true;
                    continue;
                }
                if (!SparseTerms.sameTerms(updated, current)) {
                    dnf[t] = updated;
                    changedAt[t] = now;
                    changed = true;
                }
            }
        }
        spreadIncompleteness(log, fixed, in);
    }

    /**
     * The triples in an order where the body triples of a derivation come before its head, except inside cycles: the
     * strongly connected components of head -> body edges in Tarjan's output order (a component after every component
     * it depends on), triples of a component by id. The fixpoint is the same for any order; this one gives a head the
     * finished DNFs of its non-recursive bodies on its first visit.
     */
    private static int[] bodiesFirst(DerivationLog log, int n) {
        int[] index = new int[n], low = new int[n], comp = new int[n];
        Arrays.fill(index, -1);
        boolean[] onStack = new boolean[n];
        int[] stack = new int[n];
        int sp = 0, counter = 0, comps = 0;
        int[] callNode = new int[n], callDeriv = new int[n], callBody = new int[n];
        for (int root = 0; root < n; root++) {
            if (index[root] >= 0) continue;
            int depth = 0;
            callNode[0] = root; callDeriv[0] = 0; callBody[0] = 0;
            index[root] = low[root] = counter++;
            stack[sp++] = root; onStack[root] = true;
            while (depth >= 0) {
                int v = callNode[depth];
                boolean descended = false;
                while (callDeriv[depth] < log.derivationCount(v)) {
                    int pos = log.derivation(v, callDeriv[depth]);
                    if (callBody[depth] >= log.bodyLengthAt(pos)) {
                        callDeriv[depth]++;
                        callBody[depth] = 0;
                        continue;
                    }
                    int w = log.bodyAt(pos, callBody[depth]++);
                    if (index[w] < 0) {
                        index[w] = low[w] = counter++;
                        stack[sp++] = w; onStack[w] = true;
                        depth++;
                        callNode[depth] = w; callDeriv[depth] = 0; callBody[depth] = 0;
                        descended = true;
                        break;
                    } else if (onStack[w]) {
                        low[v] = Math.min(low[v], index[w]);
                    }
                }
                if (descended) continue;
                if (low[v] == index[v]) {
                    int w;
                    do {
                        w = stack[--sp];
                        onStack[w] = false;
                        comp[w] = comps;
                    } while (w != v);
                    comps++;
                }
                depth--;
                if (depth >= 0) {
                    int u = callNode[depth];
                    low[u] = Math.min(low[u], low[v]);
                }
            }
        }
        Integer[] order = new Integer[n];
        for (int i = 0; i < n; i++) order[i] = i;
        Arrays.sort(order, Comparator.<Integer>comparingInt(i -> comp[i]).thenComparingInt(i -> i));
        int[] out = new int[n];
        for (int i = 0; i < n; i++) out[i] = order[i];
        return out;
    }

    private static boolean containsAny(int[] term, int[] sortedVars) {
        if (sortedVars.length == 0) return false;
        for (int v : term) {
            if (Arrays.binarySearch(sortedVars, v) >= 0) return true;
        }
        return false;
    }

    /**
     * Whether the DNF of a body triple of some derivation of t changed at or after the given step. A triple's own DNF
     * changes at the step that computes it, after its derivations were multiplied out, hence "at or after".
     */
    private static boolean bodyChangedSince(DerivationLog log, int t, long since, long[] changedAt) {
        for (int k = 0; k < log.derivationCount(t); k++) {
            int pos = log.derivation(t, k);
            for (int i = 0; i < log.bodyLengthAt(pos); i++) {
                if (changedAt[log.bodyAt(pos, i)] >= since) {
                    return true;
                }
            }
        }
        return false;
    }

    /** A triple with a derivation whose body contains an incomplete triple is incomplete itself. */
    private void spreadIncompleteness(DerivationLog log, boolean[] fixed, boolean[] in) {
        int n = dictionary.size();
        boolean spread = true;
        while (spread) {
            spread = false;
            for (int t = 0; t < n; t++) {
                if (incomplete[t] || fixed[t] || (in != null && !in[t])) {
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

    /** Triples that exceeded a term or expansion budget; they and their dependents are incomplete. */
    public int capped() {
        return capped;
    }

    /** The capped triples that exhausted an intermediate expansion budget. */
    public int resourceLimited() {
        return resourceLimited;
    }

    /** The passes over the triples, the triples multiplied out, and the visits skipped because no body changed. */
    public long[] work() {
        return new long[] {passes, visits, skipped};
    }

    /**
     * Remove duplicate terms and terms that contain another term. A term is absorbed only by a kept term of at most
     * its cardinality, so the terms go by increasing cardinality, and only by a kept term whose lowest variable it
     * contains, so the kept terms are indexed by their lowest variable and a term is compared with those indexed by
     * its own variables alone.
     */
    public static List<BitSet> minimize(List<BitSet> terms) {
        List<BitSet> sorted = new ArrayList<>(new LinkedHashSet<>(terms));
        sorted.sort(Comparator.comparingInt(BitSet::cardinality));
        List<BitSet> keep = new ArrayList<>();
        if (!sorted.isEmpty() && sorted.get(0).isEmpty()) {
            keep.add(sorted.get(0));   // the empty term absorbs every other
            return keep;
        }
        Map<Integer, List<BitSet>> byLowest = new HashMap<>();
        for (BitSet t : sorted) {
            boolean absorbed = false;
            for (int v = t.nextSetBit(0); v >= 0 && !absorbed; v = t.nextSetBit(v + 1)) {
                List<BitSet> candidates = byLowest.get(v);
                if (candidates == null) {
                    continue;
                }
                for (BitSet k : candidates) {
                    org.probmat.prob.EvaluationDeadline.check();
                    if (subset(k, t)) {
                        absorbed = true;
                        break;
                    }
                }
            }
            if (!absorbed) {
                keep.add(t);
                byLowest.computeIfAbsent(t.nextSetBit(0), k -> new ArrayList<>()).add(t);
            }
        }
        return keep;
    }

    private static boolean subset(BitSet k, BitSet t) {
        for (int v = k.nextSetBit(0); v >= 0; v = k.nextSetBit(v + 1)) {
            if (!t.get(v)) {
                return false;
            }
        }
        return true;
    }

    /** True if the triple was recorded or asserted. */
    public boolean covers(Triple t) {
        return dictionary.lookup(t) >= 0;
    }

    /**
     * False if the DNF of the triple depends on a triple that is neither asserted, nor recorded, nor known to the
     * external provider, or if it or a triple below it exceeded a term or expansion budget; such a DNF is a lower bound of the
     * lineage.
     */
    public boolean isComplete(Triple t) {
        int id = dictionary.lookup(t);
        return id >= 0 && !incomplete[id];
    }

    private int[][] sparse(Triple t) {
        int id = dictionary.lookup(t);
        return id < 0 ? SparseTerms.NONE : dnf[id];
    }

    /**
     * The terms of the minimal DNF, each a set of variable indices; empty if the triple is unknown. Each bit set is as
     * long as the largest variable index of its term; {@link #compact} gives the same DNF over its own variables.
     */
    public List<BitSet> terms(Triple t) {
        List<BitSet> out = new ArrayList<>();
        for (int[] term : sparse(t)) {
            BitSet b = new BitSet();
            for (int v : term) {
                b.set(v);
            }
            out.add(b);
        }
        return out;
    }

    /**
     * The minimal DNF of the triple over the variables that its terms use: appends those variables to vars, numbered
     * from 0 in the order of their first occurrence (terms in order, variables of a term by increasing index), and the
     * terms over these numbers to terms.
     */
    public void compact(Triple t, List<Triple> vars, List<BitSet> terms) {
        Map<Integer, Integer> local = new HashMap<>();
        for (int[] term : sparse(t)) {
            BitSet b = new BitSet();
            for (int v : term) {
                Integer i = local.get(v);
                if (i == null) {
                    i = vars.size();
                    local.put(v, i);
                    vars.add(variables.get(v));
                }
                b.set(i);
            }
            terms.add(b);
        }
    }

    /** The minimal DNF as sets of asserted triples. */
    public Set<Set<Triple>> clauses(Triple t) {
        Set<Set<Triple>> out = new LinkedHashSet<>();
        for (int[] term : sparse(t)) {
            Set<Triple> c = new LinkedHashSet<>();
            for (int v : term) {
                c.add(variables.get(v));
            }
            out.add(c);
        }
        return out;
    }

    /** The variables, indexed as in {@link #terms}. */
    public List<Triple> variables() {
        return variables;
    }
}
