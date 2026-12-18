package org.probmat.prob;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Triple;
import org.probmat.lineage.LineageDag;

/**
 * Read-once recognition and evaluation (Golumbic, Mintz and Rotics). A monotone formula is read-once
 * iff the co-occurrence graph of its prime implicants is a cograph and the formula is normal, that is,
 * every maximal clique of the graph is a prime implicant. The cotree of the graph gives the read-once
 * form: a disconnected graph is an OR of its components, a graph with a disconnected complement is an
 * AND of its co-components.
 */
public final class ReadOnce {
    public enum Verdict { READ_ONCE, INDUCED_P4, NOT_NORMAL, TOO_LARGE }

    /** A read-once formula: a variable, or an AND or OR of formulas with disjoint variables. */
    public record Formula(Kind kind, Triple variable, List<Formula> children) {
        public enum Kind { VAR, AND, OR }

        public double probability(ToDoubleFunction<Triple> p) {
            switch (kind) {
                case VAR:
                    return p.applyAsDouble(variable);
                case AND: {
                    double r = 1;
                    for (Formula f : children) {
                        r *= f.probability(p);
                    }
                    return r;
                }
                default: {
                    double r = 0;
                    for (Formula f : children) {
                        r = Probability.union(r, f.probability(p));
                    }
                    return r;
                }
            }
        }

        public boolean eval(java.util.function.Predicate<Triple> world) {
            switch (kind) {
                case VAR:
                    return world.test(variable);
                case AND:
                    return children.stream().allMatch(f -> f.eval(world));
                default:
                    return children.stream().anyMatch(f -> f.eval(world));
            }
        }

        @Override
        public String toString() {
            if (kind == Kind.VAR) {
                return variable.getSubject().getLocalName();
            }
            StringBuilder sb = new StringBuilder(kind == Kind.AND ? "AND(" : "OR(");
            for (int i = 0; i < children.size(); i++) {
                sb.append(i > 0 ? ", " : "").append(children.get(i));
            }
            return sb.append(')').toString();
        }
    }

    /**
     * The outcome of the test. For READ_ONCE the formula is set. For INDUCED_P4 the witness is the
     * path a-b-c-d; for NOT_NORMAL it is a maximal clique that is not a prime implicant.
     */
    public record Result(Verdict verdict, Formula formula, List<Triple> witness) {}

    private ReadOnce() {}

    public static Result test(LineageDag dag, int node, int cap) {
        Dnf dnf = Dnf.of(dag, node, cap);
        if (dnf == null) {
            return new Result(Verdict.TOO_LARGE, null, List.of());
        }
        return test(dnf, cap);
    }

    public static Result test(Dnf dnf, int cap) {
        EvaluationDeadline.check();
        List<Triple> vars = dnf.variables();
        int n = vars.size();
        if (dnf.terms().size() > cap) {
            return new Result(Verdict.TOO_LARGE, null, List.of());
        }
        BitSet used = new BitSet();
        boolean disjoint = true;
        for (BitSet t : dnf.terms()) {
            disjoint &= !used.intersects(t);
            used.or(t);
        }
        if (disjoint) {
            List<Formula> terms = new ArrayList<>();
            for (BitSet t : dnf.terms()) {
                List<Formula> factors = new ArrayList<>();
                t.stream().forEach(v -> factors.add(new Formula(Formula.Kind.VAR, vars.get(v), List.of())));
                terms.add(factors.size() == 1 ? factors.get(0) : new Formula(Formula.Kind.AND, null, factors));
            }
            Formula f = terms.size() == 1 ? terms.get(0) : new Formula(Formula.Kind.OR, null, terms);
            return new Result(Verdict.READ_ONCE, f, List.of());
        }
        int maxVariables = Integer.getInteger("probmat.readOnceMaxVariables", 2048);
        long matrixBytes = (long) n * (n + 32L);
        if (n > maxVariables || matrixBytes > Runtime.getRuntime().maxMemory() / 16) {
            return new Result(Verdict.TOO_LARGE, null, List.of());
        }
        boolean[][] adj = new boolean[n][n];
        for (BitSet t : dnf.terms()) {
            int[] vs = t.stream().toArray();
            for (int i = 0; i < vs.length; i++) {
                for (int j = i + 1; j < vs.length; j++) {
                    adj[vs[i]][vs[j]] = adj[vs[j]][vs[i]] = true;
                }
            }
        }
        List<Integer> all = new ArrayList<>();
        used.stream().forEach(all::add);
        int[] p4 = new int[4];
        Formula f = cotree(all, adj, vars, p4);
        if (f == null) {
            List<Triple> w = new ArrayList<>();
            for (int v : p4) {
                w.add(vars.get(v));
            }
            return new Result(Verdict.INDUCED_P4, null, w);
        }
        List<BitSet> cliques = implicants(f, vars, cap + 1);
        Set<BitSet> prime = new HashSet<>(dnf.terms());
        if (cliques == null || cliques.size() != prime.size() || !prime.containsAll(cliques)) {
            List<Triple> w = new ArrayList<>();
            if (cliques != null) {
                for (BitSet c : cliques) {
                    if (!prime.contains(c)) {
                        c.stream().forEach(v -> w.add(vars.get(v)));
                        break;
                    }
                }
            }
            return new Result(Verdict.NOT_NORMAL, null, w);
        }
        return new Result(Verdict.READ_ONCE, f, List.of());
    }

    /** The cotree as a formula, or null with an induced P4 written to p4. */
    private static Formula cotree(List<Integer> s, boolean[][] adj, List<Triple> vars, int[] p4) {
        if (s.size() == 1) {
            return new Formula(Formula.Kind.VAR, vars.get(s.get(0)), List.of());
        }
        List<List<Integer>> parts = components(s, adj, false);
        Formula.Kind kind = Formula.Kind.OR;
        if (parts.size() == 1) {
            parts = components(s, adj, true);
            kind = Formula.Kind.AND;
        }
        if (parts.size() == 1) {
            findP4(s, adj, p4);
            return null;
        }
        List<Formula> kids = new ArrayList<>();
        for (List<Integer> part : parts) {
            Formula k = cotree(part, adj, vars, p4);
            if (k == null) {
                return null;
            }
            kids.add(k);
        }
        return new Formula(kind, null, kids);
    }

    private static List<List<Integer>> components(List<Integer> s, boolean[][] adj, boolean complement) {
        List<List<Integer>> out = new ArrayList<>();
        Set<Integer> left = new HashSet<>(s);
        while (!left.isEmpty()) {
            int start = left.iterator().next();
            left.remove(start);
            List<Integer> comp = new ArrayList<>();
            List<Integer> stack = new ArrayList<>(List.of(start));
            while (!stack.isEmpty()) {
                int v = stack.remove(stack.size() - 1);
                comp.add(v);
                for (Integer w : new ArrayList<>(left)) {
                    if (adj[v][w] != complement) {
                        left.remove(w);
                        stack.add(w);
                    }
                }
            }
            comp.sort(null);
            out.add(comp);
        }
        return out;
    }

    /** A graph on at least two vertices that is connected and has a connected complement contains an induced P4. */
    private static void findP4(List<Integer> s, boolean[][] adj, int[] p4) {
        for (int b : s) {
            EvaluationDeadline.check();
            for (int c : s) {
                if (b == c || !adj[b][c]) {
                    continue;
                }
                for (int a : s) {
                    EvaluationDeadline.check();
                    if (a == b || a == c || !adj[a][b] || adj[a][c]) {
                        continue;
                    }
                    for (int d : s) {
                        if (d == a || d == b || d == c || !adj[c][d] || adj[b][d] || adj[a][d]) {
                            continue;
                        }
                        p4[0] = a;
                        p4[1] = b;
                        p4[2] = c;
                        p4[3] = d;
                        return;
                    }
                }
            }
        }
        throw new IllegalStateException("no induced P4 in a prime graph");
    }

    /** The prime implicants of a read-once formula, or null if there are more than cap. */
    private static List<BitSet> implicants(Formula f, List<Triple> vars, int cap) {
        if (f.kind() == Formula.Kind.VAR) {
            BitSet b = new BitSet();
            b.set(vars.indexOf(f.variable()));
            return List.of(b);
        }
        List<BitSet> acc = f.kind() == Formula.Kind.OR ? new ArrayList<>() : List.of(new BitSet());
        for (Formula k : f.children()) {
            List<BitSet> sub = implicants(k, vars, cap);
            if (sub == null) {
                return null;
            }
            if (f.kind() == Formula.Kind.OR) {
                acc.addAll(sub);
            } else {
                List<BitSet> next = new ArrayList<>();
                for (BitSet a : acc) {
                    for (BitSet b : sub) {
                        BitSet u = (BitSet) a.clone();
                        u.or(b);
                        next.add(u);
                    }
                }
                acc = next;
            }
            if (acc.size() > cap) {
                return null;
            }
        }
        return acc;
    }
}
