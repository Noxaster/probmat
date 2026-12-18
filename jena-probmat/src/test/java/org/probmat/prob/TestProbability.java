package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.probmat.RunningExample.*;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.EnumMap;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.lineage.LineageDag;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.lineage.TestLineageRecorder;

public class TestProbability {
    static final Map<Triple, Double> P = Map.of(w, 0.9, l1, 0.8, l2, 0.7, r, 0.3);
    static final Triple GOAL = var("goal");

    static LineageDag dag(String rules, Graph data) {
        LineageRecorder rec = TestLineageRecorder.materialize(LineageScope.all(), rules, data);
        return LineageDag.build(rec, data::contains);
    }

    static Triple var(String name) {
        return Triple.create(NodeFactory.createURI(EX + name), NodeFactory.createURI(EX + "p"),
            NodeFactory.createURI(EX + "o"));
    }

    /** One ground rule per term, all with head GOAL, and every variable asserted. */
    static LineageDag dnfDag(List<List<String>> terms) {
        StringBuilder rules = new StringBuilder();
        Graph data = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < terms.size(); i++) {
            rules.append("[t").append(i).append(':');
            for (String v : terms.get(i)) {
                data.add(var(v));
                rules.append(" (<").append(EX).append(v).append("> <").append(EX).append("p> <").append(EX).append("o>)");
            }
            rules.append(" -> (<").append(EX).append("goal> <").append(EX).append("p> <").append(EX).append("o>)]\n");
        }
        return dag(rules.toString(), data);
    }

    @Test
    public void runningExampleProbabilities() {
        LineageDag dag = dag(RULES, abox());
        int employed = dag.root(employedAlice);
        int bot = dag.root(bottom);
        assertEquals(0.846, Worlds.probability(dag, employed, P::get), 1e-12);
        assertEquals(0.7462, Worlds.consistency(dag, bot, P::get), 1e-12);
        double conditioned = Worlds.conditional(dag, employed, bot, P::get);
        assertEquals(0.846 * 0.7 / 0.7462, conditioned, 1e-12);
        assertEquals(0.794, conditioned, 5e-4);

        ReadOnce.Result ro = ReadOnce.test(dag, employed, 64);
        assertEquals(ReadOnce.Verdict.READ_ONCE, ro.verdict());
        assertEquals(0.846, ro.formula().probability(P::get), 1e-12);
        ReadOnce.Result rb = ReadOnce.test(dag, bot, 64);
        assertEquals(ReadOnce.Verdict.READ_ONCE, rb.verdict());
        assertEquals(1 - 0.7462, rb.formula().probability(P::get), 1e-12);
    }

    @Test
    public void readOnceFormOfEmployedAlice() {
        LineageDag dag = dag(RULES, abox());
        ReadOnce.Formula f = ReadOnce.test(dag, dag.root(employedAlice), 64).formula();
        assertEquals(ReadOnce.Formula.Kind.AND, f.kind());
        assertEquals(2, f.children().size());
        ReadOnce.Formula leaf = f.children().stream().filter(c -> c.kind() == ReadOnce.Formula.Kind.VAR).findFirst().orElseThrow();
        ReadOnce.Formula or = f.children().stream().filter(c -> c.kind() == ReadOnce.Formula.Kind.OR).findFirst().orElseThrow();
        assertEquals(w, leaf.variable());
        assertEquals(Set.of(l1, l2), Set.of(or.children().get(0).variable(), or.children().get(1).variable()));
    }

    @Test
    public void fourVertexPathIsNotReadOnce() {
        LineageDag dag = dnfDag(List.of(List.of("a", "b"), List.of("b", "c"), List.of("c", "d")));
        ReadOnce.Result res = ReadOnce.test(dag, dag.root(GOAL), 64);
        assertEquals(ReadOnce.Verdict.INDUCED_P4, res.verdict());
        List<Triple> path = res.witness();
        assertTrue(path.equals(List.of(var("a"), var("b"), var("c"), var("d")))
            || path.equals(List.of(var("d"), var("c"), var("b"), var("a"))), path.toString());
    }

    @Test
    public void wheatstoneBridgeIsNotNormal() {
        LineageDag dag = dnfDag(List.of(List.of("e1", "e4"), List.of("e2", "e5"),
            List.of("e1", "e3", "e5"), List.of("e2", "e3", "e4")));
        ReadOnce.Result res = ReadOnce.test(dag, dag.root(GOAL), 64);
        assertEquals(ReadOnce.Verdict.NOT_NORMAL, res.verdict());
        Set<Triple> clique = Set.copyOf(res.witness());
        assertTrue(clique.equals(Set.of(var("e1"), var("e3"), var("e4")))
            || clique.equals(Set.of(var("e2"), var("e3"), var("e5"))), clique.toString());
    }

    @Test
    public void randomFormulasAgreeWithEnumeration() {
        Random rnd = new Random(20260926);
        Map<ReadOnce.Verdict, Integer> seen = new EnumMap<>(ReadOnce.Verdict.class);
        for (int round = 0; round < 300; round++) {
            int n = 3 + rnd.nextInt(6);
            List<List<String>> terms = new ArrayList<>();
            int m = 1 + rnd.nextInt(5);
            for (int i = 0; i < m; i++) {
                List<String> t = new ArrayList<>();
                int size = 1 + rnd.nextInt(3);
                while (t.size() < Math.min(size, n)) {
                    String v = "v" + rnd.nextInt(n);
                    if (!t.contains(v)) {
                        t.add(v);
                    }
                }
                terms.add(t);
            }
            Map<Triple, Double> p = new HashMap<>();
            for (List<String> t : terms) {
                for (String v : t) {
                    p.computeIfAbsent(var(v), k -> 0.05 + 0.9 * rnd.nextDouble());
                }
            }
            LineageDag dag = dnfDag(terms);
            int goal = dag.root(GOAL);
            double exact = Worlds.probability(dag, goal, p::get);
            assertEquals(direct(terms, p), exact, 1e-12, terms.toString());

            Dnf dnf = Dnf.of(dag, goal, 1024);
            ReadOnce.Result res = ReadOnce.test(dnf, 1024);
            seen.merge(res.verdict(), 1, Integer::sum);
            boolean[][] adj = cooccurrence(dnf);
            List<Triple> vars = dnf.variables();
            switch (res.verdict()) {
                case READ_ONCE -> {
                    assertEquals(exact, res.formula().probability(p::get), 1e-12, terms.toString());
                    for (int mask = 0; mask < (1 << vars.size()); mask++) {
                        final int mm = mask;
                        java.util.function.Predicate<Triple> world = t -> ((mm >>> vars.indexOf(t)) & 1) != 0;
                        assertEquals(dag.eval(goal, world), res.formula().eval(world), terms.toString());
                    }
                }
                case INDUCED_P4 -> {
                    int[] q = res.witness().stream().mapToInt(vars::indexOf).toArray();
                    assertTrue(adj[q[0]][q[1]] && adj[q[1]][q[2]] && adj[q[2]][q[3]], terms.toString());
                    assertFalse(adj[q[0]][q[2]] || adj[q[1]][q[3]] || adj[q[0]][q[3]], terms.toString());
                }
                case NOT_NORMAL -> {
                    int[] c = res.witness().stream().mapToInt(vars::indexOf).toArray();
                    for (int i = 0; i < c.length; i++) {
                        for (int j = i + 1; j < c.length; j++) {
                            assertTrue(adj[c[i]][c[j]], terms.toString());
                        }
                    }
                    BitSet cb = new BitSet();
                    for (int v : c) {
                        cb.set(v);
                    }
                    for (BitSet t : dnf.terms()) {
                        BitSet rest = (BitSet) cb.clone();
                        rest.andNot(t);
                        assertFalse(rest.isEmpty(), "the clique lies inside a prime implicant: " + terms);
                    }
                }
                default -> throw new AssertionError("unexpected verdict for " + terms);
            }
        }
        assertTrue(seen.getOrDefault(ReadOnce.Verdict.READ_ONCE, 0) > 0, seen.toString());
        assertTrue(seen.getOrDefault(ReadOnce.Verdict.INDUCED_P4, 0) > 0, seen.toString());
        assertTrue(seen.getOrDefault(ReadOnce.Verdict.NOT_NORMAL, 0) > 0, seen.toString());
    }

    /** Pr of the DNF by enumerating the worlds of its variables, independent of the DAG. */
    static double direct(List<List<String>> terms, Map<Triple, Double> p) {
        Map<String, Integer> idx = new LinkedHashMap<>();
        for (List<String> t : terms) {
            for (String v : t) {
                idx.putIfAbsent(v, idx.size());
            }
        }
        double total = 0;
        for (int mask = 0; mask < (1 << idx.size()); mask++) {
            double weight = 1;
            for (Map.Entry<String, Integer> e : idx.entrySet()) {
                double q = p.get(var(e.getKey()));
                weight *= ((mask >>> e.getValue()) & 1) != 0 ? q : 1 - q;
            }
            final int mm = mask;
            if (terms.stream().anyMatch(t -> t.stream().allMatch(v -> ((mm >>> idx.get(v)) & 1) != 0))) {
                total += weight;
            }
        }
        return total;
    }

    static boolean[][] cooccurrence(Dnf dnf) {
        int n = dnf.variables().size();
        boolean[][] adj = new boolean[n][n];
        for (BitSet t : dnf.terms()) {
            int[] vs = t.stream().toArray();
            for (int i = 0; i < vs.length; i++) {
                for (int j = i + 1; j < vs.length; j++) {
                    adj[vs[i]][vs[j]] = adj[vs[j]][vs[i]] = true;
                }
            }
        }
        return adj;
    }
}
