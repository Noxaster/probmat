package org.probmat.engine;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collection;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.function.DoubleSupplier;
import java.util.function.Supplier;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Triple;
import org.probmat.lineage.LineageDnf;
import org.probmat.prob.Dnf;
import org.probmat.prob.DnfEstimator;
import org.probmat.prob.DnfBounds;
import org.probmat.prob.Estimate;
import org.probmat.prob.ExactDnf;
import org.probmat.prob.LogDnf;
import org.probmat.prob.LogBounds;
import org.probmat.prob.SignedDnfBounds;
import org.probmat.prob.JointDnf;
import org.probmat.prob.NotComputed;
import org.probmat.prob.Probability;

/**
 * Conditioning on consistency by the independent components of the lineage of bottom.
 * <p>
 * The lineage of bottom is a monotone DNF whose clauses are minimal sets of asserted triples that derive bottom, and
 * cons is the event that no clause holds. A certain triple (probability 1) holds in every world, so it is dropped from
 * the clauses; a clause that keeps no triple holds in every world, and then Pr(cons) = 0 and conditioning is undefined.
 * Otherwise Pr(cons) > 0, since the world in which every uncertain triple is false has positive probability and
 * satisfies no clause; this is decided exactly, without evaluating a probability.
 * <p>
 * The remaining clauses fall into connected components c1, ..., cm, two clauses being connected when they share a
 * triple. Components share no triple, and the triples are independent, so the events cons_c that no clause of c
 * holds are independent and Pr(cons) = Pr(cons_c1) ... Pr(cons_cm). Let C(f) be the components that share a triple
 * with the lineage lin(f) of a fact f. The event f and cons_C(f), where cons_C(f) is the conjunction of cons_c over C(f),
 * depends only on the triples of lin(f) and of C(f), which no other component uses. Hence Pr(f and cons) =
 * Pr(f and cons_C(f)) times the product of Pr(cons_c) over the other components, the same product divides Pr(cons),
 * and
 * <pre>
 *   Pr(f | cons) = Pr(f and cons_C(f)) / Pr(cons_C(f)),
 * </pre>
 * which is Pr(f) when C(f) is empty.
 * <p>
 * Over a whole graph with many components Pr(cons) can leave the range of a double long before it reaches 0, while
 * Pr(cons_C(f)) involves only the components that lin(f) touches. The
 * probabilities are kept as logarithms. With Q the clauses of C(f), lin(f) and Q split into variable-disjoint
 * parts K. Each part directly computes Pr(lin(f)_K and not Q_K), using positive sums in {@link JointDnf}, and
 * divides by Pr(not Q_K). The final answer is the independent union of these conditional events. This retains
 * rare answers even when Pr(not f and cons) and Pr(cons) would round to the same logarithm.
 * <p>
 * Both computations of a part, the joint probability and the consistency of each of its components, are Shannon
 * expansions with a budget of expansion steps. {@link #conditional} reports a part beyond the budget as
 * {@link NotComputed}. {@link #conditionalEstimate} bounds such a part instead, by two inequalities on
 * lambda = lin(f)_K, which is increasing in the triples, and cons_K = not Q_K, which is decreasing:
 * <ul>
 * <li>above, Pr(lambda | cons_K) &le; Pr(lambda): an increasing and a decreasing event are negatively correlated
 * over independent triples (Harris), so Pr(lambda and cons_K) &le; Pr(lambda) Pr(cons_K);</li>
 * <li>below, Pr(lambda | cons_K) &ge; (Pr(lambda) - Pr(Q_K)) / (1 - Pr(Q_K)), since Pr(lambda and cons_K) &ge;
 * Pr(lambda) - Pr(Q_K). The right-hand side increases in Pr(lambda) and decreases in Pr(Q_K), so a lower bound on
 * Pr(lambda) and an upper bound cbar on Pr(Q_K) keep it a lower bound; it is clamped at 0, and taken as 0 when
 * cbar = 1.</li>
 * </ul>
 * Pr(lambda) is enclosed by {@link DnfBounds#bounds}. Consistency components and completed joint expansions use
 * {@link SignedDnfBounds}, which retains rounding error at each operation, including logarithms. Variable-disjoint parts
 * combine by independent union, and the lower bound is formed as 1 - (1 - Pr(lambda)) / Pr(cons_K) in log space.
 * <p>
 * Pr(cons) itself has the same fallback in {@link #consistencyEstimate} and {@link #log10ConsistencyBounds}: the
 * outward-rounded product over the consistency components. When every component completes within the conditioning
 * budget, the value is exact.
 */
public final class ConflictComponents {
    private final ToDoubleFunction<Triple> probability;
    private final long budget;
    private final boolean split;
    private final boolean certainClause;
    private final Map<Triple, Integer> componentOf = new HashMap<>();
    private final List<List<Set<Triple>>> clauses = new ArrayList<>();
    private final List<Set<Triple>> triples = new ArrayList<>();
    private double[] logConsistency;
    private String[] beyondBudget;
    private double[][] logConsistencyBounds;

    /** One variable-disjoint part: the clauses of the lineage, the clauses of bottom, and their components. */
    private record Part(List<Set<Triple>> positive, List<Set<Triple>> forbidden, BitSet components) {}

    /**
     * As {@link #ConflictComponents(Collection, ToDoubleFunction, long)} with the default budget of the expansions,
     * {@link ExactDnf#DEFAULT_BUDGET}.
     */
    public ConflictComponents(Collection<? extends Collection<Triple>> bottom, ToDoubleFunction<Triple> probability) {
        this(bottom, probability, ExactDnf.DEFAULT_BUDGET);
    }

    /**
     * @param bottom the clauses of the lineage of bottom over asserted triples
     * @param probability the probability of an asserted triple
     * @param budget the expansion steps of one joint probability and of the consistency of one component
     */
    public ConflictComponents(Collection<? extends Collection<Triple>> bottom, ToDoubleFunction<Triple> probability,
                              long budget) {
        this(bottom, probability, budget, splitByDefault());
    }

    /**
     * Whether the clauses of bottom are split into independent components and the conditioning into
     * variable-disjoint parts: on unless -Dprobmat.conflictComponents=single.
     */
    static boolean splitByDefault() {
        return !"single".equals(System.getProperty("probmat.conflictComponents"));
    }

    /**
     * @param split whether to split the clauses of bottom into independent components and the conditioning into
     *              variable-disjoint parts; with false every clause of bottom forms one component and a fact whose
     *              lineage shares a triple with bottom is conditioned on all of it in one expansion
     */
    public ConflictComponents(Collection<? extends Collection<Triple>> bottom, ToDoubleFunction<Triple> probability,
                              long budget, boolean split) {
        this.probability = probability;
        this.budget = budget;
        this.split = split;
        List<Set<Triple>> reduced = new ArrayList<>();
        boolean certain = false;
        for (Collection<Triple> c : bottom) {
            Set<Triple> r = reduce(c);
            if (r == null) {
                continue;
            }
            if (r.isEmpty()) {
                certain = true;
                break;
            }
            reduced.add(r);
        }
        this.certainClause = certain;
        if (certain) {
            return;
        }
        Map<Triple, Integer> index = new HashMap<>();
        List<BitSet> terms = new ArrayList<>();
        List<Triple> variables = new ArrayList<>();
        for (Set<Triple> c : reduced) {
            BitSet b = new BitSet();
            for (Triple t : c) {
                b.set(index.computeIfAbsent(t, k -> {
                    variables.add(k);
                    return variables.size() - 1;
                }));
            }
            terms.add(b);
        }
        if (!split) {
            List<BitSet> minimal = LineageDnf.minimize(terms);
            if (!minimal.isEmpty()) {
                clauses.add(new ArrayList<>());
                triples.add(new LinkedHashSet<>());
                for (BitSet t : minimal) {
                    Set<Triple> c = new LinkedHashSet<>();
                    t.stream().forEach(v -> c.add(variables.get(v)));
                    clauses.get(0).add(c);
                    triples.get(0).addAll(c);
                }
                for (Triple t : triples.get(0)) {
                    componentOf.put(t, 0);
                }
            }
            return;
        }
        // A clause absorbs only clauses that contain all its triples, so the minimization runs within the components
        // of the clauses as given. An absorbed clause may connect triples that the minimal clauses leave apart, so the
        // components are formed again from the minimal clauses.
        int[] given = new int[variables.size()];
        int[] parent = new int[variables.size()];
        for (int i = 0; i < parent.length; i++) {
            given[i] = i;
            parent[i] = i;
        }
        union(given, terms);
        Map<Integer, List<BitSet>> byRoot = new LinkedHashMap<>();
        for (BitSet t : terms) {
            byRoot.computeIfAbsent(find(given, t.nextSetBit(0)), k -> new ArrayList<>()).add(t);
        }
        for (List<BitSet> group : byRoot.values()) {
            List<BitSet> minimal = LineageDnf.minimize(group);
            union(parent, minimal);
            Map<Integer, Integer> idOfRoot = new HashMap<>();
            for (BitSet t : minimal) {
                int root = find(parent, t.nextSetBit(0));
                Integer id = idOfRoot.get(root);
                if (id == null) {
                    id = clauses.size();
                    idOfRoot.put(root, id);
                    clauses.add(new ArrayList<>());
                    triples.add(new LinkedHashSet<>());
                }
                Set<Triple> c = new LinkedHashSet<>();
                t.stream().forEach(v -> c.add(variables.get(v)));
                clauses.get(id).add(c);
                triples.get(id).addAll(c);
            }
        }
        for (int id = 0; id < triples.size(); id++) {
            for (Triple t : triples.get(id)) {
                componentOf.put(t, id);
            }
        }
    }

    /**
     * The clause without its certain triples, or null if it has an impossible triple (probability 0) and so holds in
     * no world.
     */
    private Set<Triple> reduce(Collection<Triple> clause) {
        Set<Triple> r = new LinkedHashSet<>();
        for (Triple t : clause) {
            double p = probability.applyAsDouble(t);
            if (p <= 0.0) {
                return null;
            }
            if (p < 1.0) {
                r.add(t);
            }
        }
        return r;
    }

    /** Whether Pr(cons) > 0, that is, no clause of bottom consists of certain triples only. */
    public boolean consistent() {
        return !certainClause;
    }

    /** Whether the clauses were split into independent components (false under -Dprobmat.conflictComponents=single). */
    public boolean split() {
        return split;
    }

    /** The number of components; 0 when some clause is certain. */
    public int size() {
        return clauses.size();
    }

    /** The number of uncertain triples of each component, by component. */
    public int[] componentSizes() {
        int[] out = new int[triples.size()];
        for (int i = 0; i < out.length; i++) {
            out[i] = triples.get(i).size();
        }
        return out;
    }

    /** The number of clauses of each component, by component. */
    public int[] componentClauses() {
        int[] out = new int[clauses.size()];
        for (int i = 0; i < out.length; i++) {
            out[i] = clauses.get(i).size();
        }
        return out;
    }

    /** How many components have each number of uncertain triples. */
    public Map<Integer, Integer> sizeHistogram() {
        Map<Integer, Integer> h = new TreeMap<>();
        for (int s : componentSizes()) {
            h.merge(s, 1, Integer::sum);
        }
        return h;
    }

    /**
     * ln Pr(cons_c) of component c, computed on first use. Throws {@link NotComputed} when the expansion exceeds the
     * budget, and again on every later call without expanding again.
     */
    public double logConsistency(int c) {
        if (logConsistency == null) {
            logConsistency = new double[clauses.size()];
            Arrays.fill(logConsistency, Double.NaN);
            beyondBudget = new String[clauses.size()];
        }
        if (beyondBudget[c] != null) {
            throw new NotComputed(beyondBudget[c]);
        }
        if (Double.isNaN(logConsistency[c])) {
            try {
                logConsistency[c] = LogDnf.logFalse(dnf(clauses.get(c)), probability, budget);
            } catch (NotComputed beyond) {
                beyondBudget[c] = beyond.getMessage();
                throw beyond;
            }
        }
        return logConsistency[c];
    }

    /**
     * Bounds on ln Pr(cons_c), retaining rounding error through the expansion and its fallback.
     */
    double[] logConsistencyBounds(int c) {
        if (logConsistencyBounds == null) {
            logConsistencyBounds = new double[clauses.size()][];
        }
        if (logConsistencyBounds[c] == null) {
            LogBounds bounds = SignedDnfBounds.falseProbability(dnf(clauses.get(c)), probability,
                    DnfEstimator.BOUND_BUDGET);
            logConsistencyBounds[c] = new double[] {bounds.lower(), bounds.upper()};
        }
        return logConsistencyBounds[c];
    }

    /** ln Pr(cons), the sum over the components; -infinity when some clause is certain. */
    public double logConsistency() {
        if (certainClause) {
            return Double.NEGATIVE_INFINITY;
        }
        double r = 0.0;
        for (int c = 0; c < clauses.size(); c++) {
            r += logConsistency(c);
        }
        return r;
    }

    /** log10 Pr(cons). */
    public double log10Consistency() {
        return logConsistency() / Math.log(10.0);
    }

    /** Pr(cons) as a double, which underflows to 0 below about 1e-308 although Pr(cons) > 0; see {@link #consistent}. */
    public double consistency() {
        return certainClause ? 0.0 : Math.exp(logConsistency());
    }

    /** Bounds on ln Pr(cons) for a consistent ABox, equal and exact when no component exceeds the budget. */
    private record LogInterval(double lower, double upper, boolean exact) {}

    /**
     * ln Pr(cons) as {@link #logConsistency()} when every component stays within the budget; otherwise the sums over
     * the components of {@link #logConsistencyBounds}, the components being independent, rounded outwards.
     */
    private LogInterval logConsistencyInterval() {
        double sum = 0.0;
        boolean exact = true;
        for (int c = 0; c < clauses.size() && exact; c++) {
            try {
                sum += logConsistency(c);
            } catch (NotComputed beyond) {
                exact = false;
            }
        }
        if (exact) {
            return new LogInterval(sum, sum, true);
        }
        double lower = 0.0;
        double upper = 0.0;
        for (int c = 0; c < clauses.size(); c++) {
            double[] b = logConsistencyBounds(c);
            lower = Math.nextDown(lower + b[0]);
            upper = Math.min(0.0, Math.nextUp(upper + b[1]));
        }
        return new LogInterval(lower, upper, false);
    }

    /**
     * Pr(cons) as an estimate: {@link Estimate.Method#EXACT} with the value of {@link #consistency()} when the
     * consistency of every component stays within the budget, and exactly 0 when some clause is certain. Otherwise
     * sound bounds from outward-rounded evaluations of every component. Below the range of a double the bounds
     * become [0, a positive subnormal value], and
     * {@link #log10ConsistencyBounds} still tells them.
     */
    public Estimate consistencyEstimate() {
        if (certainClause) {
            return Estimate.exact(0.0);
        }
        LogInterval log = logConsistencyInterval();
        if (log.exact()) {
            return Estimate.exact(Math.exp(log.lower()));
        }
        return new LogBounds(log.lower(), log.upper()).probabilityBounds();
    }

    /**
     * {lower, upper} of log10 Pr(cons): both {@link #log10Consistency()} when every component stays within the
     * budget, otherwise the bounds of {@link #consistencyEstimate} in log10, which do not underflow. The lower end is
     * -infinity only when the lower end of some component is 0; both are -infinity when some clause is certain.
     */
    public double[] log10ConsistencyBounds() {
        if (certainClause) {
            return new double[] {Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY};
        }
        LogInterval log = logConsistencyInterval();
        double ln10 = Math.log(10.0);
        if (log.exact()) {
            double v = log.lower() / ln10;
            return new double[] {v, v};
        }
        return new LogBounds(log.lower(), log.upper()).log10();
    }

    /**
     * The components that share a triple with the lineage, given as clauses over asserted triples, by their index.
     */
    public BitSet touched(Collection<? extends Collection<Triple>> lineage) {
        BitSet out = new BitSet();
        for (Collection<Triple> c : lineage) {
            for (Triple t : c) {
                Integer id = componentOf.get(t);
                if (id != null) {
                    out.set(id);
                }
            }
        }
        return out;
    }

    /**
     * Pr(phi | cons) of a formula phi given by its lineage, a DNF over asserted triples, as in the class comment.
     *
     * @param ifUntouched Pr(phi), returned when no component shares a triple with the lineage
     * @throws IllegalStateException when Pr(cons) = 0
     * @throws NotComputed when a part exceeds the budget
     */
    public double conditional(Collection<? extends Collection<Triple>> lineage, DoubleSupplier ifUntouched) {
        if (certainClause) {
            throw new IllegalStateException("Pr(cons) = 0: conditioning on consistency is undefined");
        }
        List<Set<Triple>> reduced = reduceLineage(lineage);
        if (reduced == null) {
            return 1.0;
        }
        BitSet touched = touched(reduced);
        if (touched.isEmpty()) {
            return ifUntouched.getAsDouble();
        }
        double answer = 0.0;
        for (Part part : parts(reduced, touched)) {
            answer = Probability.union(answer, exact(part));
        }
        return answer;
    }

    /**
     * Pr(phi | cons) as {@link #conditional}, or sound bounds on it when a part exceeds the budget, as in the class
     * comment. The estimate is exact, and equal to {@link #conditional}, when every part stays within the budget.
     *
     * @param ifUntouched the estimate of Pr(phi), returned when no component shares a triple with the lineage
     * @throws IllegalStateException when Pr(cons) = 0
     */
    public Estimate conditionalEstimate(Collection<? extends Collection<Triple>> lineage,
                                        Supplier<Estimate> ifUntouched) {
        if (certainClause) {
            throw new IllegalStateException("Pr(cons) = 0: conditioning on consistency is undefined");
        }
        List<Set<Triple>> reduced = reduceLineage(lineage);
        if (reduced == null) {
            return Estimate.exact(1.0);
        }
        BitSet touched = touched(reduced);
        if (touched.isEmpty()) {
            return ifUntouched.get();
        }
        double answer = 0.0;
        double lower = 0.0;
        double upper = 0.0;
        boolean bounded = false;
        List<Part> parts = parts(reduced, touched);
        List<Boolean> completed = new ArrayList<>();
        for (Part part : parts) {
            try {
                double x = exact(part);
                answer = Probability.union(answer, x);
                completed.add(true);
            } catch (NotComputed beyond) {
                bounded = true;
                completed.add(false);
            }
        }
        if (!bounded) return Estimate.exact(answer);
        for (int i = 0; i < parts.size(); i++) {
            Part part = parts.get(i);
            double[] b;
            if (completed.get(i)) {
                LogBounds joint = SignedDnfBounds.joint(dnf(part.positive()), dnf(part.forbidden()), probability,
                        DnfEstimator.BOUND_BUDGET);
                LogBounds cons = LogBounds.ONE;
                for (int c = part.components().nextSetBit(0); c >= 0; c = part.components().nextSetBit(c + 1)) {
                    double[] cb = logConsistencyBounds(c);
                    cons = cons.multiply(new LogBounds(cb[0], cb[1]));
                }
                Estimate interval = joint.divide(cons);
                b = new double[] {interval.lower(), interval.upper()};
            } else {
                b = bounds(part);
            }
            lower = Probability.unionLower(lower, b[0]);
            upper = Probability.unionUpper(upper, b[1]);
        }
        return Estimate.bounds(lower, upper);
    }

    /** The lineage without its certain triples and impossible clauses, or null when a clause is certain. */
    private List<Set<Triple>> reduceLineage(Collection<? extends Collection<Triple>> lineage) {
        List<Set<Triple>> reduced = new ArrayList<>();
        for (Collection<Triple> c : lineage) {
            Set<Triple> r = reduce(c);
            if (r == null) {
                continue;
            }
            if (r.isEmpty()) {
                return null;
            }
            reduced.add(r);
        }
        return reduced;
    }

    /** The clauses of the lineage and of the touched components, split into variable-disjoint parts. */
    private List<Part> parts(List<Set<Triple>> reduced, BitSet touched) {
        if (!split) {
            // one part holding the whole lineage and every clause of the (single) component of bottom
            List<Set<Triple>> forbidden = new ArrayList<>();
            for (int c = touched.nextSetBit(0); c >= 0; c = touched.nextSetBit(c + 1)) {
                forbidden.addAll(clauses.get(c));
            }
            return List.of(new Part(new ArrayList<>(reduced), forbidden, (BitSet) touched.clone()));
        }
        List<Set<Triple>> all = new ArrayList<>(reduced);
        List<Integer> origin = new ArrayList<>();
        reduced.forEach(c -> origin.add(-1));
        for (int c = touched.nextSetBit(0); c >= 0; c = touched.nextSetBit(c + 1)) {
            for (Set<Triple> q : clauses.get(c)) {
                all.add(q);
                origin.add(c);
            }
        }
        List<Part> out = new ArrayList<>();
        for (List<Integer> part : parts(all)) {
            List<Set<Triple>> positive = new ArrayList<>();
            List<Set<Triple>> forbidden = new ArrayList<>();
            BitSet comps = new BitSet();
            for (int i : part) {
                if (origin.get(i) >= 0) {
                    comps.set(origin.get(i));
                    forbidden.add(all.get(i));
                } else {
                    positive.add(all.get(i));
                }
            }
            out.add(new Part(positive, forbidden, comps));
        }
        return out;
    }

    /**
     * Pr(lambda_K | cons_K) of a part: Pr(lambda_K and not Q_K) from {@link JointDnf}, divided by the product of
     * Pr(cons_c) over its components. Throws {@link NotComputed} when either exceeds the budget.
     */
    private double exact(Part part) {
        double joint = JointDnf.logProbability(dnf(part.positive()), dnf(part.forbidden()), probability, budget);
        double cons = 0.0;
        BitSet comps = part.components();
        for (int c = comps.nextSetBit(0); c >= 0; c = comps.nextSetBit(c + 1)) {
            cons += logConsistency(c);
        }
        return Math.min(1.0, Math.exp(joint - cons));
    }

    /**
     * Sound bounds {lower, upper} on Pr(lambda_K | cons_K) of a part beyond the budget, as in the class comment:
     * Pr(lambda_K) above, and 1 - (1 - Pr(lambda_K)) / Pr(cons_K) below, with a lower bound on Pr(lambda_K), a lower
     * bound on Pr(cons_K), and both ends rounded outwards.
     */
    private double[] bounds(Part part) {
        Dnf d = dnf(part.positive());
        Estimate lambda = DnfBounds.bounds(d.terms(), probabilities(d), DnfEstimator.BOUND_BUDGET);
        double lambdaUpper = lambda.upper();
        LogBounds cons = LogBounds.ONE;
        BitSet comps = part.components();
        for (int c = comps.nextSetBit(0); c >= 0; c = comps.nextSetBit(c + 1)) {
            double[] b = logConsistencyBounds(c);
            cons = cons.multiply(new LogBounds(b[0], b[1]));
        }
        LogBounds miss = LogBounds.interval(lambda.lower(), lambda.upper()).complement();
        double lower = Probability.down(1.0 - miss.divide(cons).upper());
        return new double[] {Math.min(lower, lambdaUpper), lambdaUpper};
    }

    private double[] probabilities(Dnf d) {
        double[] p = new double[d.variables().size()];
        for (int i = 0; i < p.length; i++) {
            p[i] = probability.applyAsDouble(d.variables().get(i));
        }
        return p;
    }

    /** The clauses grouped into variable-disjoint parts, as lists of their indices. */
    private static List<List<Integer>> parts(List<Set<Triple>> clauses) {
        int n = clauses.size();
        int[] parent = new int[n];
        for (int i = 0; i < n; i++) {
            parent[i] = i;
        }
        Map<Triple, Integer> owner = new HashMap<>();
        for (int i = 0; i < n; i++) {
            for (Triple t : clauses.get(i)) {
                Integer o = owner.putIfAbsent(t, i);
                if (o != null) {
                    parent[find(parent, i)] = find(parent, o);
                }
            }
        }
        Map<Integer, List<Integer>> groups = new LinkedHashMap<>();
        for (int i = 0; i < n; i++) {
            groups.computeIfAbsent(find(parent, i), k -> new ArrayList<>()).add(i);
        }
        return new ArrayList<>(groups.values());
    }

    private static Dnf dnf(List<Set<Triple>> clauses) {
        List<Triple> vars = new ArrayList<>();
        Map<Triple, Integer> index = new HashMap<>();
        List<BitSet> terms = new ArrayList<>();
        for (Set<Triple> c : clauses) {
            BitSet b = new BitSet();
            for (Triple v : c) {
                b.set(index.computeIfAbsent(v, k -> {
                    vars.add(k);
                    return vars.size() - 1;
                }));
            }
            terms.add(b);
        }
        return Dnf.of(vars, terms);
    }

    /** Joins the variables of each term in the union-find forest. */
    private static void union(int[] parent, List<BitSet> terms) {
        for (BitSet t : terms) {
            int first = t.nextSetBit(0);
            for (int v = t.nextSetBit(first + 1); v >= 0; v = t.nextSetBit(v + 1)) {
                parent[find(parent, v)] = find(parent, first);
            }
        }
    }

    private static int find(int[] parent, int i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }
}
