package org.probmat.plan;

import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.probmat.io.AnnotatedGraph;
import org.probmat.prob.Probability;
import org.probmat.plan.PlanSet.Atom;
import org.probmat.plan.PlanSet.Relation;

/**
 * Evaluates a safe relation whose minimized rewriting has only single-atom CQs directly on the annotated triples,
 * without SPARQL. The lineage of an answer is then the disjunction of the asserted triples that match one of the
 * atoms, so its probability is 1 - prod (1 - p) over the distinct matching triples, and 1 when one of them is
 * certain. The SPARQL plan of the same relation computes the same independent union through aggregates.
 */
public final class DirectSafePlans {
    private DirectSafePlans() {}

    /** The probability of every fact of the relation in the materialization. */
    public static Map<Triple, Double> run(Relation r, String namespace, Graph materialized, AnnotatedGraph abox) {
        if (r.atoms() == null) {
            throw new IllegalArgumentException(r.name() + " has no single-atom rewriting");
        }
        Map<Triple, Double> out = new LinkedHashMap<>();
        ExtendedIterator<Triple> facts = r.arity() == 1
                ? materialized.find(Node.ANY, RDF.type.asNode(), r.node())
                : materialized.find(Node.ANY, r.node(), Node.ANY);
        while (facts.hasNext()) {
            Triple f = facts.next();
            Node a = f.getSubject();
            Node c = r.arity() == 2 ? f.getObject() : null;
            Set<Triple> matches = new HashSet<>();
            for (Atom atom : r.atoms()) {
                match(atom, a, c, namespace, abox.asserted(), matches);
            }
            double any = 0.0;
            boolean certain = false;
            for (Triple t : matches) {
                double p = abox.probability(t);
                if (p >= 1.0) {
                    certain = true;
                } else {
                    any = Probability.union(any, p);
                }
            }
            out.put(f, certain ? 1.0 : any);
        }
        return out;
    }

    private static void match(Atom atom, Node a, Node c, String namespace, Graph asserted, Set<Triple> out) {
        List<String> terms = atom.terms();
        Node[] pattern = new Node[terms.size()];
        for (int i = 0; i < pattern.length; i++) {
            String t = terms.get(i);
            pattern[i] = t.equals("#a") ? a : t.equals("#c") ? c : Node.ANY;
            if (pattern[i] == null) {
                throw new IllegalArgumentException("the atom " + atom + " uses #c in a unary relation");
            }
        }
        Node rel = NodeFactory.createURI(org.probmat.planner.RuleModel.iri(namespace, atom.relation()));
        ExtendedIterator<Triple> it = pattern.length == 1
                ? asserted.find(pattern[0], RDF.type.asNode(), rel)
                : asserted.find(pattern[0], rel, pattern[1]);
        Map<String, Node> bound = new HashMap<>();
        while (it.hasNext()) {
            Triple t = it.next();
            Node[] got = pattern.length == 1 ? new Node[] {t.getSubject()} : new Node[] {t.getSubject(), t.getObject()};
            bound.clear();
            boolean ok = true;
            for (int i = 0; i < got.length && ok; i++) {
                String term = terms.get(i);
                if (term.startsWith("?")) {
                    Node prev = bound.putIfAbsent(term, got[i]);
                    ok = prev == null || prev.equals(got[i]);
                }
            }
            if (ok) {
                out.add(t);
            }
        }
    }
}
