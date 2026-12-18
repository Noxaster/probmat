package org.probmat.plan;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.probmat.prob.NotComputed;

/**
 * The lineage of a fact of a relation with a finite rewriting, from the rewriting instead of recorded rule firings:
 * every match of a CQ of the minimized rewriting over the asserted triples, with {@code #a} and {@code #c} bound to the
 * answer, gives the clause of the matched triples, and the minimal clauses form the minimal DNF. Every derivation of
 * the fact unfolds into a CQ of the rewriting whose match uses a subset of the leaves of the derivation, and every
 * match derives the fact, so the minimal DNF is the one of the recorded lineage. The variables of a CQ may take any
 * node, the answer included.
 */
public final class RewritingLineage {
    private RewritingLineage() {}

    /** The matches that the enumeration keeps before minimizing, per clause of the cap. */
    static final int MATCHES_PER_CLAUSE = 16;

    /**
     * The minimal DNF of the answer a (c null for a unary relation) of the given rewriting, as clauses of asserted
     * triples; throws {@link NotComputed} when the minimal DNF has more than {@code cap} clauses, as the recorded
     * lineage does, or the matches exceed {@link #MATCHES_PER_CLAUSE} times the cap.
     */
    public static Set<Set<Triple>> clauses(List<List<PlanSet.Atom>> ucq, String namespace, Node a, Node c,
                                           Graph asserted, int cap) {
        List<Set<Triple>> all = new ArrayList<>();
        long limit = (long) cap * MATCHES_PER_CLAUSE;
        for (List<PlanSet.Atom> cq : ucq) {
            Map<String, Node> env = new HashMap<>();
            env.put("#a", a);
            if (c != null) {
                env.put("#c", c);
            }
            match(order(cq, env.keySet()), 0, env, new ArrayList<>(), namespace, asserted, all, limit);
        }
        Set<Set<Triple>> out = minimize(all);
        if (out.size() > cap) {
            throw new NotComputed("the lineage from the rewriting exceeds " + cap + " terms");
        }
        return out;
    }

    /** The atoms in an order where each one shares as many terms as possible with the ones before it. */
    private static List<PlanSet.Atom> order(List<PlanSet.Atom> cq, Set<String> bound) {
        List<PlanSet.Atom> rest = new ArrayList<>(cq);
        List<PlanSet.Atom> out = new ArrayList<>();
        Set<String> known = new LinkedHashSet<>(bound);
        while (!rest.isEmpty()) {
            PlanSet.Atom best = null;
            int score = -1;
            for (PlanSet.Atom x : rest) {
                int s = 0;
                for (String t : x.terms()) {
                    if (known.contains(t)) {
                        s++;
                    }
                }
                if (s > score) {
                    best = x;
                    score = s;
                }
            }
            rest.remove(best);
            out.add(best);
            known.addAll(best.terms());
        }
        return out;
    }

    private static void match(List<PlanSet.Atom> atoms, int i, Map<String, Node> env, List<Triple> used,
                              String namespace, Graph asserted, List<Set<Triple>> out, long limit) {
        if (i == atoms.size()) {
            out.add(new LinkedHashSet<>(used));
            if (out.size() > limit) {
                throw new NotComputed("the rewriting has more than " + limit + " matches");
            }
            return;
        }
        PlanSet.Atom atom = atoms.get(i);
        List<String> terms = atom.terms();
        Node rel = NodeFactory.createURI(org.probmat.planner.RuleModel.iri(namespace, atom.relation()));
        Node s = term(terms.get(0), env);
        ExtendedIterator<Triple> it = terms.size() == 1 ? asserted.find(s, RDF.type.asNode(), rel)
                : asserted.find(s, rel, term(terms.get(1), env));
        List<Triple> found = it.toList();
        for (Triple t : found) {
            Node[] got = terms.size() == 1 ? new Node[] {t.getSubject()} : new Node[] {t.getSubject(), t.getObject()};
            List<String> bound = new ArrayList<>();
            boolean ok = true;
            for (int k = 0; k < got.length && ok; k++) {
                String v = terms.get(k);
                Node prev = env.get(v);
                if (prev == null) {
                    if (!v.startsWith("?")) {
                        throw new IllegalArgumentException("an unbound constant " + v + " in " + atom);
                    }
                    env.put(v, got[k]);
                    bound.add(v);
                } else if (!prev.equals(got[k])) {
                    ok = false;
                }
            }
            if (ok) {
                used.add(t);
                match(atoms, i + 1, env, used, namespace, asserted, out, limit);
                used.remove(used.size() - 1);
            }
            bound.forEach(env::remove);
        }
    }

    private static Node term(String t, Map<String, Node> env) {
        Node n = env.get(t);
        return n == null ? Node.ANY : n;
    }

    private static Set<Set<Triple>> minimize(List<Set<Triple>> clauses) {
        List<Set<Triple>> sorted = new ArrayList<>(new LinkedHashSet<>(clauses));
        sorted.sort(Comparator.comparingInt(Set::size));
        Set<Set<Triple>> keep = new LinkedHashSet<>();
        for (Set<Triple> c : sorted) {
            if (keep.stream().noneMatch(c::containsAll)) {
                keep.add(c);
            }
        }
        return keep;
    }
}
