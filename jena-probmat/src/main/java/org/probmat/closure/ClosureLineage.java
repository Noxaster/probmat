package org.probmat.closure;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.OptionalDouble;
import java.util.Set;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.probmat.prob.Estimate;
import org.probmat.lineage.ClauseBudget;

/**
 * The lineage and the probability of the pairs of one transitive property.
 * <p>
 * The edges are the triples of the property that are asserted or derived by rules other than transitivity, each with
 * its lineage over asserted triples. A pair (x, z) holds in a world exactly when the edges present in the world
 * contain a path from x to z, or a cycle through x when z = x; its lineage is the disjunction, over the simple paths
 * or cycles, of the conjunction of the edge lineages. For a symmetric property the two directions of an edge share one
 * lineage, so the graph is undirected.
 * <p>
 * A property that is not symmetric can still have undirected edges: when a symmetric property is a subproperty of
 * it, one asserted triple of the subproperty yields the arcs (x, y) and (y, x) with the same lineage. Two such arcs
 * are present in exactly the same worlds, so they are one undirected edge with one random variable, which a path can
 * use in either direction; the graph is then mixed. More generally, the clauses of the lineage of an arc split into
 * components that share no asserted triple, each an independent alternative way for the arc to be present, and a
 * component that the lineages of (x, y) and (y, x) both contain is an undirected edge, while the remaining components
 * of each arc stay a directed edge in its direction. Every other arc stays directed.
 * <p>
 * When the edge lineages use pairwise disjoint asserted triples, the edges are independent and the probability of a
 * pair is a two-terminal reliability, which {@link TwoTerminal} computes on the block-cut tree and the reduced cores,
 * on the mixed graph when some edges are undirected. Otherwise the probability comes from the path lineage.
 */
public final class ClosureLineage {
    private final boolean symmetric;
    private final Map<Node, Integer> vertex = new LinkedHashMap<>();
    private final List<int[]> arcs = new ArrayList<>();
    private final List<Set<Set<Triple>>> arcLineage = new ArrayList<>();
    private final Map<Integer, List<Integer>> out = new HashMap<>();
    private final List<Boolean> certainArc = new ArrayList<>();
    private final Map<Integer, Set<Integer>> certainReach = new HashMap<>();
    private final boolean reuseCertainReach;

    /** The largest number of partial clauses that the path enumeration of one pair may build. */
    public static final int MAX_PATH_CLAUSES = 2_000;

    /** The largest number of partial clauses that all path enumerations of this property may build together. */
    public static final long TOTAL_PATH_CLAUSES = 5_000_000L;

    private final long pairLimit;
    private final long totalLimit;
    private long built;
    private long builtTotal;
    private boolean prepared;
    private boolean independent;
    private double[] edgeP;
    private TwoTerminal twoTerminal;
    private TwoTerminal structure;
    /** The edges of the reliability graph, whether each is undirected, and the asserted triples of their lineages. */
    private int[][] edgeEnds;
    private boolean[] edgeUndirected;
    private Set<Triple> edgeVariables = Set.of();
    /** The edges usable out of and into every vertex, for the searches of {@link #reach}; built on first use. */
    private int[][] usableOut;
    private int[][] usableIn;

    /**
     * @param symmetric whether the property is symmetric; then every edge is walked in both directions
     * @param edges the edges with their lineages over asserted triples
     */
    public ClosureLineage(boolean symmetric, Map<Triple, Set<Set<Triple>>> edges) {
        this(symmetric, edges, Long.getLong("probmat.pathMaxClauses", MAX_PATH_CLAUSES),
                Long.getLong("probmat.pathTotalClauses", TOTAL_PATH_CLAUSES));
    }

    ClosureLineage(boolean symmetric, Map<Triple, Set<Set<Triple>>> edges, long pairLimit, long totalLimit) {
        this(symmetric, edges, pairLimit, totalLimit, Boolean.getBoolean("probmat.reuseCertainReach"));
    }

    ClosureLineage(boolean symmetric, Map<Triple, Set<Set<Triple>>> edges, long pairLimit, long totalLimit,
            boolean reuseCertainReach) {
        if (pairLimit <= 0 || totalLimit <= 0) throw new IllegalArgumentException("path budgets must be positive");
        this.pairLimit = pairLimit;
        this.totalLimit = totalLimit;
        this.symmetric = symmetric;
        for (Map.Entry<Triple, Set<Set<Triple>>> e : edges.entrySet()) {
            int u = vertex(e.getKey().getSubject());
            int v = vertex(e.getKey().getObject());
            arc(u, v, e.getValue());
            if (symmetric && u != v) {
                arc(v, u, e.getValue());
            }
        }
        this.reuseCertainReach = reuseCertainReach && !certainArc.contains(false);
    }

    private void arc(int u, int v, Set<Set<Triple>> lineage) {
        out.computeIfAbsent(u, k -> new ArrayList<>()).add(arcs.size());
        arcs.add(new int[] {u, v});
        arcLineage.add(lineage);
        certainArc.add(lineage.contains(Set.of()));
    }

    /**
     * Whether a path of certain edges (lineage with the empty clause) leads from s to t != s. Such a pair holds in
     * every world, so its lineage is true and its probability is 1, whatever the blocks it crosses; certain
     * hierarchies (class or part-of graphs of real ontologies) would otherwise exceed the block limits.
     */
    private boolean certainlyConnected(int s, int t) {
        if (s == t) {
            return false;
        }
        return certainReach.computeIfAbsent(s, start -> {
            Set<Integer> seen = new HashSet<>();
            java.util.ArrayDeque<Integer> stack = new java.util.ArrayDeque<>();
            stack.push(start);
            while (!stack.isEmpty()) {
                int u = stack.pop();
                for (int a : out.getOrDefault(u, List.of())) {
                    int v = arcs.get(a)[1];
                    if (certainArc.get(a) && seen.add(v)) {
                        stack.push(v);
                    }
                }
            }
            return seen;
        }).contains(t);
    }

    private int vertex(Node n) {
        return vertex.computeIfAbsent(n, k -> vertex.size());
    }

    /** The minimal DNF of the pair (x, z) over asserted triples; empty if x or z has no edge. */
    public Set<Set<Triple>> lineage(Node x, Node z) {
        Integer s = vertex.get(x);
        Integer t = vertex.get(z);
        if (s == null || t == null) {
            return Set.of();
        }
        if (certainlyConnected(s, t)) {
            return Set.of(Set.of());
        }
        if (builtTotal > totalLimit) {
            throw new org.probmat.prob.NotComputed("the path enumeration of this closure exceeded its total budget of "
                    + totalLimit + " partial clauses");
        }
        int largest = structure().largestBlockOnPath(s, t);
        if (largest > TwoTerminal.MAX_BLOCK_EDGES) {
            throw new org.probmat.prob.NotComputed("the path lineage of a closure pair crosses a block of " + largest
                    + " edges, above " + TwoTerminal.MAX_BLOCK_EDGES);
        }
        List<Set<Triple>> all = new ArrayList<>();
        Set<Integer> onPath = new HashSet<>();
        onPath.add(s);
        built = 0;
        walk(s, t, onPath, List.of(Set.of()), all, new ClauseBudget());
        return minimize(all);
    }

    private void walk(int u, int target, Set<Integer> onPath, List<Set<Triple>> acc, List<Set<Triple>> all,
            ClauseBudget budget) {
        for (int a : out.getOrDefault(u, List.of())) {
            int v = arcs.get(a)[1];
            if (v != target && onPath.contains(v)) {
                continue;
            }
            budget.product(acc, arcLineage.get(a));
            List<Set<Triple>> next = new ArrayList<>();
            for (Set<Triple> c : acc) {
                for (Set<Triple> d : arcLineage.get(a)) {
                    Set<Triple> m = new HashSet<>(c);
                    m.addAll(d);
                    next.add(m);
                }
            }
            next = new ArrayList<>(minimize(next));
            built += next.size();
            builtTotal += next.size();
            if (builtTotal > totalLimit) {
                throw new org.probmat.prob.NotComputed("the path enumeration of this closure exceeded its total budget of "
                        + totalLimit + " partial clauses");
            }
            if (built > pairLimit) {
                throw new org.probmat.prob.NotComputed("the path lineage of a closure pair exceeds "
                        + pairLimit + " partial clauses");
            }
            if (v == target) {
                all.addAll(next);
            } else if (!onPath.contains(v)) {
                onPath.add(v);
                walk(v, target, onPath, next, all, budget);
                onPath.remove(v);
            }
        }
    }

    private static Set<Set<Triple>> minimize(List<Set<Triple>> clauses) {
        List<Set<Triple>> sorted = new ArrayList<>(new LinkedHashSet<>(clauses));
        sorted.sort((a, b) -> Integer.compare(a.size(), b.size()));
        Set<Set<Triple>> keep = new LinkedHashSet<>();
        for (Set<Triple> c : sorted) {
            boolean absorbed = false;
            for (Set<Triple> k : keep) {
                // Equal-width clauses were deduplicated above. Only a smaller clause can absorb c.
                if (k.size() == c.size()) break;
                if (c.containsAll(k)) {
                    absorbed = true;
                    break;
                }
            }
            if (!absorbed) {
                keep.add(c);
            }
        }
        return keep;
    }

    /**
     * Pr(x, z) as a two-terminal reliability when the edges are independent; empty otherwise. The probability of an
     * edge is the probability of its lineage, which the caller evaluates. The edges, their probabilities and the
     * independence test are computed once for all pairs; {@link TwoTerminal} shares the cores of the blocks.
     */
    public OptionalDouble reliability(Node x, Node z, ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        Integer s = vertex.get(x);
        Integer t = vertex.get(z);
        if (s == null || t == null) {
            return OptionalDouble.of(0.0);
        }
        if (certainlyConnected(s, t)) {
            return OptionalDouble.of(1.0);
        }
        prepare(lineageProbability);
        if (!independent) {
            return OptionalDouble.empty();
        }
        return OptionalDouble.of(s.equals(t) ? twoTerminal.selfReliabilityCached(s, edgeP)
                : twoTerminal.reliabilityCached(s, t, edgeP));
    }

    /**
     * As {@link #reliability}, as an estimate that also covers the pairs beyond the cores the store enumerates (see
     * {@link TwoTerminal#reliabilityEstimate}); empty when the edges are not independent.
     */
    public Optional<Estimate> reliabilityEstimate(Node x, Node z,
            ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        Integer s = vertex.get(x);
        Integer t = vertex.get(z);
        if (s == null || t == null) {
            return Optional.of(Estimate.exact(0.0));
        }
        if (certainlyConnected(s, t)) {
            return Optional.of(Estimate.exact(1.0));
        }
        prepare(lineageProbability);
        if (!independent) {
            return Optional.empty();
        }
        return Optional.of(s.equals(t) ? twoTerminal.selfReliabilityEstimate(s, edgeP)
                : twoTerminal.reliabilityEstimate(s, t, edgeP));
    }

    /**
     * Whether the edge lineages use pairwise disjoint asserted triples, so that the probability of a pair is a
     * two-terminal reliability; the edges, their probabilities and this test are computed once.
     */
    public boolean independent(ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        prepare(lineageProbability);
        return independent;
    }

    /**
     * The uncertain asserted triples of the edge lineages; each lies in the lineage of one edge only. Empty unless the
     * edges are {@link #independent}.
     */
    public Set<Triple> edgeVariables() {
        return java.util.Collections.unmodifiableSet(edgeVariables);
    }

    /**
     * The probability that a new vertex s reaches goal, where s has one arc to each node of targets and the other
     * edges are those of this property: that for some i the arc to targets[i] is present and targets[i] is goal or
     * the edges present contain a path from targets[i] to goal. The targets are distinct; the arcs are independent of
     * each other and of the edges, with the probabilities arcP; a target need not be a vertex of the edges.
     * <p>
     * Only the targets and edges on a walk from a target to goal matter. With one such target c, the value is
     * arcP[c] times the reliability of the pair (c, goal), which the blocks of this property share with all pairs;
     * when every such target is goal or reaches goal over certain edges, it is the probability that one of their arcs
     * is present. Otherwise s, the arcs to those targets and the edges between the vertices on such walks form a graph
     * of its own, which {@link TwoTerminal} decomposes at its cut vertices and whose cores it reduces and enumerates.
     * Empty when the edges are not independent; throws {@link org.probmat.prob.NotComputed} when a core exceeds the
     * limits of TwoTerminal.
     */
    public OptionalDouble reach(List<Node> targets, double[] arcP, Node goal,
            ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        prepare(lineageProbability);
        if (!independent) {
            return OptionalDouble.empty();
        }
        return OptionalDouble.of(reach(targets, arcP, goal, false).lower());
    }

    /**
     * As {@link #reach}, as an estimate that also covers the graphs beyond the cores the store enumerates (see
     * {@link TwoTerminal#reliabilityEstimate}); empty when the edges are not independent.
     */
    public Optional<Estimate> reachEstimate(List<Node> targets, double[] arcP, Node goal,
            ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        prepare(lineageProbability);
        if (!independent) {
            return Optional.empty();
        }
        return Optional.of(reach(targets, arcP, goal, true));
    }

    private Estimate reach(List<Node> targets, double[] arcP, Node goal, boolean estimate) {
        if (targets.size() != arcP.length) {
            throw new IllegalArgumentException(arcP.length + " probabilities for " + targets.size() + " targets");
        }
        Integer t = vertex.get(goal);
        // With only certain edges the cached reachable set is the exact set in every world.
        // Keep the original order of the independent source arcs, including arcs to isolated goals.
        if (reuseCertainReach) {
            double any = 0.0;
            for (int i = 0; i < targets.size(); i++) {
                Node c = targets.get(i);
                Integer v = vertex.get(c);
                if (c.equals(goal) || (v != null && t != null && certainlyConnected(v, t))) {
                    any = org.probmat.prob.Probability.union(any, arcP[i]);
                }
            }
            return Estimate.exact(any);
        }
        java.util.BitSet inside = targets.size() > 1 && t != null ? between(targets, t) : null;
        List<Integer> relevant = new ArrayList<>();
        for (int i = 0; i < targets.size(); i++) {
            Node c = targets.get(i);
            Integer v = vertex.get(c);
            if (c.equals(goal) || (targets.size() == 1 && v != null && t != null)
                    || (inside != null && v != null && inside.get(v))) {
                relevant.add(i);
            }
        }
        if (relevant.isEmpty()) {
            return Estimate.exact(0.0);
        }
        boolean certain = true;
        for (int i : relevant) {
            Node c = targets.get(i);
            certain &= c.equals(goal) || certainlyConnected(vertex.get(c), t);
        }
        if (certain) {
            double any = 0;
            for (int i : relevant) {
                any = org.probmat.prob.Probability.union(any, arcP[i]);
            }
            return Estimate.exact(any);
        }
        if (relevant.size() == 1) {
            int i = relevant.get(0);
            int v = vertex.get(targets.get(i));
            Estimate pair = estimate ? twoTerminal.reliabilityEstimate(v, t, edgeP)
                    : Estimate.exact(twoTerminal.reliabilityCached(v, t, edgeP));
            return Estimate.exact(arcP[i]).times(pair);
        }
        // Several targets reach goal, which is then a vertex of the edges, and so is every relevant target.
        Map<Integer, Integer> local = new HashMap<>();
        List<int[]> es = new ArrayList<>();
        List<Double> ps = new ArrayList<>();
        List<Boolean> und = new ArrayList<>();
        for (int i : relevant) {
            es.add(new int[] {0, local.computeIfAbsent(vertex.get(targets.get(i)), k -> 1 + local.size())});
            ps.add(arcP[i]);
            und.add(false);
        }
        java.util.BitSet kept = new java.util.BitSet(edgeEnds.length);
        for (int u = inside.nextSetBit(0); u >= 0; u = inside.nextSetBit(u + 1)) {
            for (int e : usableOut[u]) {
                if (inside.get(other(e, u)) && !kept.get(e)) {
                    kept.set(e);
                    es.add(new int[] {local.computeIfAbsent(edgeEnds[e][0], k -> 1 + local.size()),
                            local.computeIfAbsent(edgeEnds[e][1], k -> 1 + local.size())});
                    ps.add(edgeP[e]);
                    und.add(edgeUndirected[e]);
                }
            }
        }
        double[] p = new double[ps.size()];
        boolean[] flags = new boolean[und.size()];
        for (int i = 0; i < p.length; i++) {
            p[i] = ps.get(i);
            flags[i] = und.get(i);
        }
        TwoTerminal graph = new TwoTerminal(1 + local.size(), es.toArray(new int[0][]), flags);
        int exit = local.get(t);
        return estimate ? graph.reliabilityEstimate(0, exit, p) : Estimate.exact(graph.reliabilityCached(0, exit, p));
    }

    /**
     * The vertices on a walk from a target to t over usable edges: those reachable from a target that reach t. Empty
     * when no target reaches t; a target that is t counts as reaching it.
     */
    private java.util.BitSet between(List<Node> targets, int t) {
        usable();
        java.util.BitSet forward = new java.util.BitSet(vertex.size());
        java.util.ArrayDeque<Integer> stack = new java.util.ArrayDeque<>();
        for (Node c : targets) {
            Integer v = vertex.get(c);
            if (v != null && !forward.get(v)) {
                forward.set(v);
                stack.push(v);
            }
        }
        while (!stack.isEmpty()) {
            int u = stack.pop();
            for (int e : usableOut[u]) {
                int w = other(e, u);
                if (!forward.get(w)) {
                    forward.set(w);
                    stack.push(w);
                }
            }
        }
        java.util.BitSet inside = new java.util.BitSet(vertex.size());
        if (!forward.get(t)) {
            return inside;
        }
        inside.set(t);
        stack.push(t);
        while (!stack.isEmpty()) {
            int v = stack.pop();
            for (int e : usableIn[v]) {
                int w = other(e, v);
                if (forward.get(w) && !inside.get(w)) {
                    inside.set(w);
                    stack.push(w);
                }
            }
        }
        return inside;
    }

    /**
     * The edges usable out of and into each vertex, built once: a directed edge from its first vertex to its second,
     * an undirected edge both ways; an edge from a vertex to itself is on no path and is left out.
     */
    private synchronized void usable() {
        if (usableOut != null) {
            return;
        }
        int n = vertex.size();
        int[] outCount = new int[n];
        int[] inCount = new int[n];
        for (int e = 0; e < edgeEnds.length; e++) {
            int u = edgeEnds[e][0];
            int v = edgeEnds[e][1];
            if (u == v) {
                continue;
            }
            outCount[u]++;
            inCount[v]++;
            if (edgeUndirected[e]) {
                outCount[v]++;
                inCount[u]++;
            }
        }
        int[][] outs = new int[n][];
        int[][] ins = new int[n][];
        for (int v = 0; v < n; v++) {
            outs[v] = new int[outCount[v]];
            ins[v] = new int[inCount[v]];
        }
        int[] o = new int[n];
        int[] i = new int[n];
        for (int e = 0; e < edgeEnds.length; e++) {
            int u = edgeEnds[e][0];
            int v = edgeEnds[e][1];
            if (u == v) {
                continue;
            }
            outs[u][o[u]++] = e;
            ins[v][i[v]++] = e;
            if (edgeUndirected[e]) {
                outs[v][o[v]++] = e;
                ins[u][i[u]++] = e;
            }
        }
        usableIn = ins;
        usableOut = outs;
    }

    private int other(int e, int v) {
        return edgeEnds[e][0] == v ? edgeEnds[e][1] : edgeEnds[e][0];
    }

    /** Computes the estimates of the large blocks ahead, in parallel; see {@link TwoTerminal#prepareEstimates}. */
    public void prepareEstimates(ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        prepare(lineageProbability);
        if (independent) {
            twoTerminal.prepareEstimates(edgeP);
        }
    }

    /** The counts of {@link TwoTerminal#estimateProfile}; empty before the first estimate. */
    public Map<String, Number> estimateProfile() {
        return twoTerminal == null ? Map.of() : twoTerminal.estimateProfile();
    }

    /** The block-cut structure of the arcs, built once, for the size test before a path enumeration. */
    private TwoTerminal structure() {
        if (structure == null) {
            structure = new TwoTerminal(vertex.size(), arcs.toArray(new int[0][]), !symmetric);
        }
        return structure;
    }

    private void prepare(ToDoubleFunction<Set<Set<Triple>>> lineageProbability) {
        if (prepared) {
            return;
        }
        List<int[]> edges = new ArrayList<>();
        List<Set<Set<Triple>>> lineages = new ArrayList<>();
        List<Boolean> undirected = new ArrayList<>();
        if (symmetric) {
            Map<Long, Integer> pairIndex = new HashMap<>();
            for (int a = 0; a < arcs.size(); a++) {
                int u = Math.min(arcs.get(a)[0], arcs.get(a)[1]);
                int v = Math.max(arcs.get(a)[0], arcs.get(a)[1]);
                long key = ((long) u << 32) | v;
                Integer i = pairIndex.get(key);
                if (i == null) {
                    pairIndex.put(key, edges.size());
                    edges.add(new int[] {u, v});
                    lineages.add(new LinkedHashSet<>(arcLineage.get(a)));
                } else {
                    Set<Set<Triple>> merged = new LinkedHashSet<>(lineages.get(i));
                    merged.addAll(arcLineage.get(a));
                    lineages.set(i, minimize(new ArrayList<>(merged)));
                }
            }
        } else {
            mixedEdges(edges, lineages, undirected);
        }
        Set<Triple> used = new HashSet<>();
        independent = true;
        for (Set<Set<Triple>> l : lineages) {
            Set<Triple> vars = new HashSet<>();
            l.forEach(vars::addAll);
            for (Triple v : vars) {
                if (!used.add(v)) {
                    independent = false;
                }
            }
        }
        if (!independent) {
            prepared = true;
            return;
        }
        double[] probabilities = new double[edges.size()];
        for (int i = 0; i < probabilities.length; i++) {
            probabilities[i] = lineageProbability.applyAsDouble(lineages.get(i));
        }
        edgeVariables = used;
        edgeEnds = edges.toArray(new int[0][]);
        edgeUndirected = new boolean[edgeEnds.length];
        for (int i = 0; i < edgeUndirected.length; i++) {
            edgeUndirected[i] = symmetric || undirected.get(i);
        }
        if (symmetric) {
            twoTerminal = new TwoTerminal(vertex.size(), edges.toArray(new int[0][]), false);
        } else {
            boolean[] flags = new boolean[undirected.size()];
            for (int i = 0; i < flags.length; i++) {
                flags[i] = undirected.get(i);
            }
            twoTerminal = new TwoTerminal(vertex.size(), edges.toArray(new int[0][]), flags);
        }
        edgeP = probabilities;
        prepared = true;
    }

    /**
     * The edges of a property that is not symmetric: the arcs, except that a pair of opposite arcs whose lineages
     * share asserted triples gives an undirected edge for the components of clauses (see {@link #components}) that
     * both lineages contain, and a directed edge for the remaining clauses of each arc, if any. Each edge comes at the
     * position of the first of its arcs, so a graph without such pairs keeps its arcs, in order, as directed edges.
     * Opposite arcs that share asserted triples but no component stay as they are, and the test of independence then
     * rejects the graph.
     */
    private void mixedEdges(List<int[]> edges, List<Set<Set<Triple>>> lineages, List<Boolean> undirected) {
        Map<Long, Integer> arcAt = new HashMap<>();
        for (int a = 0; a < arcs.size(); a++) {
            arcAt.put(pairKey(arcs.get(a)[0], arcs.get(a)[1]), a);
        }
        List<List<Set<Set<Triple>>>> parts = new ArrayList<>();
        for (int a = 0; a < arcs.size(); a++) {
            parts.add(null);
        }
        for (int a = 0; a < arcs.size(); a++) {
            int u = arcs.get(a)[0];
            int v = arcs.get(a)[1];
            Integer b = arcAt.get(pairKey(v, u));
            if (u == v || b == null || b < a || !shareTriples(arcLineage.get(a), arcLineage.get(b))) {
                continue;
            }
            Set<Set<Triple>> la = arcLineage.get(a);
            Set<Set<Triple>> lb = arcLineage.get(b);
            Set<Set<Triple>> common = new LinkedHashSet<>();
            Set<Set<Triple>> onlyA = new LinkedHashSet<>();
            Set<Set<Triple>> onlyB = new LinkedHashSet<>();
            if (la.equals(lb)) {
                common.addAll(la);
            } else {
                List<Set<Set<Triple>>> ca = components(la);
                List<Set<Set<Triple>>> cb = components(lb);
                for (Set<Set<Triple>> c : ca) {
                    (cb.contains(c) ? common : onlyA).addAll(c);
                }
                for (Set<Set<Triple>> c : cb) {
                    if (!ca.contains(c)) {
                        onlyB.addAll(c);
                    }
                }
            }
            if (common.isEmpty()) {
                continue;
            }
            parts.set(a, Arrays.asList(common, onlyA));
            parts.set(b, Arrays.asList(null, onlyB));
        }
        for (int a = 0; a < arcs.size(); a++) {
            List<Set<Set<Triple>>> part = parts.get(a);
            if (part == null) {
                edges.add(arcs.get(a));
                lineages.add(arcLineage.get(a));
                undirected.add(false);
                continue;
            }
            if (part.get(0) != null) {
                edges.add(arcs.get(a));
                lineages.add(part.get(0));
                undirected.add(true);
            }
            if (!part.get(1).isEmpty()) {
                edges.add(arcs.get(a));
                lineages.add(part.get(1));
                undirected.add(false);
            }
        }
    }

    private static long pairKey(int u, int v) {
        return ((long) u << 32) | (v & 0xffffffffL);
    }

    private static boolean shareTriples(Set<Set<Triple>> a, Set<Set<Triple>> b) {
        Set<Triple> vars = new HashSet<>();
        a.forEach(vars::addAll);
        for (Set<Triple> c : b) {
            for (Triple t : c) {
                if (vars.contains(t)) {
                    return true;
                }
            }
        }
        return false;
    }

    /**
     * The clauses of a DNF grouped into components: two clauses are in one component when they share an asserted
     * triple, directly or through other clauses. Components share no triple, so they are independent, and the DNF holds
     * when one of them does.
     */
    static List<Set<Set<Triple>>> components(Set<Set<Triple>> dnf) {
        List<Set<Triple>> clauses = new ArrayList<>(dnf);
        int[] parent = new int[clauses.size()];
        for (int i = 0; i < parent.length; i++) {
            parent[i] = i;
        }
        Map<Triple, Integer> firstClause = new HashMap<>();
        for (int i = 0; i < clauses.size(); i++) {
            for (Triple t : clauses.get(i)) {
                Integer j = firstClause.putIfAbsent(t, i);
                if (j != null) {
                    parent[find(parent, i)] = find(parent, j);
                }
            }
        }
        Map<Integer, Set<Set<Triple>>> byRoot = new LinkedHashMap<>();
        for (int i = 0; i < clauses.size(); i++) {
            byRoot.computeIfAbsent(find(parent, i), k -> new LinkedHashSet<>()).add(clauses.get(i));
        }
        return new ArrayList<>(byRoot.values());
    }

    private static int find(int[] parent, int i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }
}
