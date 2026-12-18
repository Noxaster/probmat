package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.OptionalDouble;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;

/**
 * Closures of a transitive property path that is not symmetric, over edges of a symmetric subproperty pp (one asserted
 * triple yields the arcs (x, y) and (y, x)) and of a directed subproperty pd: the
 * opposite arcs of one pp triple are one undirected edge, and every pair, (x, x) included, gets the probability of the
 * enumeration of the worlds of the asserted triples.
 */
public class TestClosureLineage {

    static final String NS = "http://ex.org/";

    @Test
    void certainReachReuseAgreesWithSearchIncludingCyclesAndIsolatedGoals() {
        var edges = new LinkedHashMap<Triple, Set<Set<Triple>>>();
        for (int[] arc : new int[][] {{0, 1}, {1, 0}, {1, 2}, {3, 2}, {4, 5}}) {
            edges.put(triple(arc[0], "p", arc[1]), Set.of(Set.of()));
        }
        for (boolean symmetric : List.of(false, true)) {
            ClosureLineage cached = new ClosureLineage(symmetric, edges, 100, 1000, true);
            ClosureLineage search = new ClosureLineage(symmetric, edges, 100, 1000, false);
            for (int mask = 0; mask < 128; mask++) {
                List<Node> targets = new ArrayList<>();
                for (int i = 0; i < 7; i++) if ((mask & (1 << i)) != 0) targets.add(node(i));
                double[] p = new double[targets.size()];
                for (int i = 0; i < p.length; i++) p[i] = (i + 1) * 0.1;
                for (int goal = 0; goal < 8; goal++) {
                    double ref = search.reach(targets, p, node(goal), l -> 1.0).orElseThrow();
                    assertEquals(ref, cached.reach(targets, p, node(goal), l -> 1.0).orElseThrow(), 1e-14);
                    assertEquals(Estimate.exact(ref),
                            cached.reachEstimate(targets, p, node(goal), l -> 1.0).orElseThrow());
                }
            }
        }
    }

    @Test
    void uncertainEdgeStillUsesReliability() {
        Triple link = triple(0, "p", 1);
        var graph = new ClosureLineage(false, Map.of(link, Set.of(Set.of(link))), 100, 1000, true);
        var result = graph.reach(List.of(node(0), node(1)), new double[] {0.6, 0.2}, node(1), l -> 0.5);
        assertEquals(0.44, result.orElseThrow(), 1e-14);
    }

    static Node node(int i) {
        return NodeFactory.createURI(NS + "i" + i);
    }

    static Triple triple(int x, String p, int y) {
        return Triple.create(node(x), NodeFactory.createURI(NS + p), node(y));
    }

    /** Asserted triples of pp and pd with their probabilities. */
    record Instance(int n, Map<Triple, Double> asserted) {}

    /**
     * The edges of path as the engine builds them: path(x, y) has the clause {pp(x, y)} through the subproperty, the
     * clause {pp(y, x)} through the symmetry of pp and the subproperty, and {pd(x, y)}.
     */
    static Map<Triple, Set<Set<Triple>>> edges(Instance inst) {
        Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
        for (Triple t : inst.asserted().keySet()) {
            int x = index(t.getSubject());
            int y = index(t.getObject());
            if (t.getPredicate().getURI().endsWith("pp")) {
                edges.computeIfAbsent(triple(x, "path", y), k -> new LinkedHashSet<>()).add(Set.of(t));
                edges.computeIfAbsent(triple(y, "path", x), k -> new LinkedHashSet<>()).add(Set.of(t));
            } else {
                edges.computeIfAbsent(triple(x, "path", y), k -> new LinkedHashSet<>()).add(Set.of(t));
            }
        }
        return edges;
    }

    static int index(Node n) {
        return Integer.parseInt(n.getURI().substring((NS + "i").length()));
    }

    @Test
    public void pathLimitsDoNotReturnPartialAnswers() {
        var graph = new LinkedHashMap<Triple, Set<Set<Triple>>>();
        var a = triple(0, "pd", 1);
        var b = triple(1, "pd", 3);
        var c = triple(0, "pd", 2);
        var d = triple(2, "pd", 3);
        for (Triple edge : List.of(a, b, c, d)) graph.put(edge, Set.of(Set.of(edge)));
        assertThrows(IllegalArgumentException.class, () -> new ClosureLineage(false, graph, 0, 4));
        var limited = new ClosureLineage(false, graph, 3, 10);
        assertThrows(NotComputed.class, () -> limited.lineage(node(0), node(3)));
        var exact = new ClosureLineage(false, graph, 4, 4);
        assertEquals(Set.of(Set.of(a, b), Set.of(c, d)), exact.lineage(node(0), node(3)));
        assertTrue(assertThrows(NotComputed.class, () -> exact.lineage(node(0), node(3)))
                .getMessage().contains("total budget"));
    }

    @Test
    public void tenDiamondsNeedMoreThanTheDefaultPairBudget() {
        var graph = new LinkedHashMap<Triple, Set<Set<Triple>>>();
        for (int i = 0; i < 30; i += 3) {
            for (int v : List.of(i + 1, i + 2)) {
                for (Triple edge : List.of(triple(i, "pd", v), triple(v, "pd", i + 3))) {
                    graph.put(edge, Set.of(Set.of(edge)));
                }
            }
        }
        var standard = new ClosureLineage(false, graph, ClosureLineage.MAX_PATH_CLAUSES, 100000);
        assertThrows(NotComputed.class, () -> standard.lineage(node(0), node(30)));
        var expanded = new ClosureLineage(false, graph, 4092, 100000);
        var paths = expanded.lineage(node(0), node(30));
        assertEquals(1024, paths.size());
        assertTrue(paths.stream().allMatch(path -> path.size() == 20));
    }

    static Instance random(Random rnd) {
        return random(rnd, false);
    }

    /** A random instance; with dyadic, probabilities of 1/4, 1/2, 3/4 and 1, so that every value below is exact. */
    static Instance random(Random rnd, boolean dyadic) {
        int n = 4 + rnd.nextInt(4);
        Map<Triple, Double> asserted = new LinkedHashMap<>();
        int budget = 9 + rnd.nextInt(5);
        while (asserted.size() < budget) {
            int x = rnd.nextInt(n);
            int y = rnd.nextInt(n);
            double r = rnd.nextDouble();
            double p = dyadic ? (1 + rnd.nextInt(4)) / 4.0
                    : rnd.nextDouble() < 0.1 ? 1.0 : 0.1 + 0.8 * rnd.nextDouble();
            if (x == y) {
                if (r < 0.1) {
                    asserted.putIfAbsent(triple(x, "pd", x), p);
                }
            } else if (r < 0.5) {
                asserted.putIfAbsent(triple(x, "pp", y), p);
            } else {
                asserted.putIfAbsent(triple(x, "pd", y), p);
            }
        }
        return new Instance(n, asserted);
    }

    /** Pr(path(x, z)) for all x and z: z reachable from x by at least one arc, over the worlds of the asserted triples. */
    static double[][] enumerate(Instance inst) {
        List<Triple> facts = new ArrayList<>(inst.asserted().keySet());
        int n = inst.n();
        double[][] pr = new double[n][n];
        for (long mask = 0; mask < (1L << facts.size()); mask++) {
            double w = 1;
            List<int[]> arcs = new ArrayList<>();
            for (int i = 0; i < facts.size(); i++) {
                double p = inst.asserted().get(facts.get(i));
                boolean present = ((mask >>> i) & 1) != 0;
                w *= present ? p : 1 - p;
                if (present) {
                    int x = index(facts.get(i).getSubject());
                    int y = index(facts.get(i).getObject());
                    arcs.add(new int[] {x, y});
                    if (facts.get(i).getPredicate().getURI().endsWith("pp")) {
                        arcs.add(new int[] {y, x});
                    }
                }
            }
            if (w == 0) {
                continue;
            }
            for (int x = 0; x < n; x++) {
                boolean[] seen = new boolean[n];
                java.util.ArrayDeque<Integer> queue = new java.util.ArrayDeque<>(List.of(x));
                while (!queue.isEmpty()) {
                    int u = queue.poll();
                    for (int[] a : arcs) {
                        if (a[0] == u && !seen[a[1]]) {
                            seen[a[1]] = true;
                            queue.add(a[1]);
                        }
                    }
                }
                for (int z = 0; z < n; z++) {
                    if (seen[z]) {
                        pr[x][z] += w;
                    }
                }
            }
        }
        return pr;
    }

    /** Pr of a small DNF over asserted triples, by enumeration of its variables. */
    static double dnfProbability(Set<Set<Triple>> dnf, Map<Triple, Double> p) {
        List<Triple> vars = new ArrayList<>();
        dnf.forEach(c -> c.forEach(t -> {
            if (!vars.contains(t)) {
                vars.add(t);
            }
        }));
        double total = 0;
        for (long mask = 0; mask < (1L << vars.size()); mask++) {
            double w = 1;
            Set<Triple> present = new LinkedHashSet<>();
            for (int i = 0; i < vars.size(); i++) {
                boolean on = ((mask >>> i) & 1) != 0;
                w *= on ? p.get(vars.get(i)) : 1 - p.get(vars.get(i));
                if (on) {
                    present.add(vars.get(i));
                }
            }
            if (dnf.stream().anyMatch(present::containsAll)) {
                total += w;
            }
        }
        return total;
    }

    @Test
    public void mixedClosuresAgreeWithTheWorldsOfTheAssertedTriples() {
        check(new Random(61), false, 1e-12);
    }

    /** With dyadic probabilities every value is exact, so the reliabilities equal the enumeration bit for bit. */
    @Test
    public void mixedClosuresWithDyadicProbabilitiesAreExact() {
        check(new Random(62), true, 0.0);
    }

    static void check(Random rnd, boolean dyadic, double eps) {
        int pairs = 0;
        int lineages = 0;
        int split = 0;
        for (int round = 0; round < 80; round++) {
            Instance inst = random(rnd, dyadic);
            if (round % 4 == 0) {
                List<Triple> pps = inst.asserted().keySet().stream()
                        .filter(t -> t.getPredicate().getURI().endsWith("pp")).toList();
                if (!pps.isEmpty()) {
                    Triple t = pps.get(rnd.nextInt(pps.size()));
                    Triple pd = triple(index(t.getSubject()), "pd", index(t.getObject()));
                    if (!inst.asserted().containsKey(pd)) {
                        inst.asserted().put(pd, dyadic ? 0.75 : 0.3 + 0.5 * rnd.nextDouble());
                        split++;
                    }
                }
            }
            if (round % 5 == 1) {
                List<Triple> pps = inst.asserted().keySet().stream()
                        .filter(t -> t.getPredicate().getURI().endsWith("pp")).toList();
                if (!pps.isEmpty()) {
                    Triple t = pps.get(rnd.nextInt(pps.size()));
                    inst.asserted().putIfAbsent(triple(index(t.getObject()), "pp", index(t.getSubject())),
                            dyadic ? 0.5 : 0.45);
                }
            }
            double[][] expected = enumerate(inst);
            ClosureLineage cl = new ClosureLineage(false, edges(inst));
            for (int x = 0; x < inst.n(); x++) {
                for (int z = 0; z < inst.n(); z++) {
                    OptionalDouble r = cl.reliability(node(x), node(z), d -> dnfProbability(d, inst.asserted()));
                    assertTrue(r.isPresent(), "round " + round + ": the edges are independent");
                    assertEquals(expected[x][z], r.getAsDouble(), eps, "round " + round + ": " + x + " to " + z);
                    Optional<Estimate> e = cl.reliabilityEstimate(node(x), node(z),
                            d -> dnfProbability(d, inst.asserted()));
                    assertTrue(e.isPresent() && e.get().isExact(), "round " + round);
                    assertEquals(expected[x][z], e.get().lower(), eps, "round " + round + ": " + x + " to " + z);
                    try {
                        Set<Set<Triple>> lineage = cl.lineage(node(x), node(z));
                        assertEquals(expected[x][z], lineage.isEmpty() ? 0.0
                                : dnfProbability(lineage, inst.asserted()), Math.max(eps, 1e-12),
                                "round " + round + ": path lineage of " + x + " to " + z);
                        lineages++;
                    } catch (NotComputed beyond) {
                        // the path enumeration of a dense instance exceeds its limit
                    }
                    pairs++;
                }
            }
        }
        assertTrue(pairs > 1000, pairs + " pairs");
        assertTrue(lineages > pairs / 2, lineages + " path lineages of " + pairs + " pairs");
        assertTrue(split > 5, split + " pd arcs on a pp edge");
    }

    @Test
    public void edgesThatShareTriplesOtherwiseAreNotIndependent() {
        Triple f = triple(0, "f", 1);
        Triple g = triple(0, "g", 1);
        Map<Triple, Double> p = Map.of(f, 0.5, g, 0.6);
        Map<Triple, Set<Set<Triple>>> sameTripleTwoPairs = new LinkedHashMap<>();
        sameTripleTwoPairs.put(triple(0, "path", 1), Set.of(Set.of(f)));
        sameTripleTwoPairs.put(triple(2, "path", 3), Set.of(Set.of(f)));
        assertFalse(new ClosureLineage(false, sameTripleTwoPairs).reliability(node(0), node(1),
                d -> dnfProbability(d, p)).isPresent());
        Map<Triple, Set<Set<Triple>>> overlapping = new LinkedHashMap<>();
        overlapping.put(triple(0, "path", 1), Set.of(Set.of(f, g)));
        overlapping.put(triple(1, "path", 0), Set.of(Set.of(f)));
        assertFalse(new ClosureLineage(false, overlapping).reliability(node(0), node(1),
                d -> dnfProbability(d, p)).isPresent());
    }

    @Test
    public void componentsOfALineage() {
        Triple a = triple(0, "a", 1);
        Triple b = triple(0, "b", 1);
        Triple c = triple(0, "c", 1);
        Triple d = triple(0, "d", 1);
        Set<Set<Triple>> dnf = new LinkedHashSet<>(List.of(Set.of(a, b), Set.of(c), Set.of(b, d)));
        List<Set<Set<Triple>>> cs = ClosureLineage.components(dnf);
        assertEquals(2, cs.size());
        assertTrue(cs.contains(Set.of(Set.of(a, b), Set.of(b, d))));
        assertTrue(cs.contains(Set.of(Set.of(c))));
    }
}
