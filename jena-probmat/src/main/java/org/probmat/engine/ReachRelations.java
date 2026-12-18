package org.probmat.engine;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.ClauseEntry;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.probmat.plan.PlanSet;
import org.probmat.plan.PlanSet.Kind;
import org.probmat.plan.PlanSet.Relation;

/**
 * The relations whose facts are reached by one first edge and then a path of a transitive relation, found in the rules.
 * <p>
 * A binary relation R with a lineage plan is a <em>reach relation</em> with first-edge relations A and transitive
 * relation T when
 * <ol>
 * <li>every rule with a head atom of R is, up to the names and the order of the body atoms, either
 * {@code P(x, z) -> R(x, z)} or {@code P(x, y), T(y, z) -> R(x, z)} with P in A, three distinct variables and no
 * constant or builtin;</li>
 * <li>A is the set of the relations P of both forms: every P that starts a chain also derives R alone, and conversely
 * (in OWL, {@code P ⊑ R} together with {@code P ∘ T ⊑ R});</li>
 * <li>T is transitive and has a closure plan, and the relations of A differ from R and T;</li>
 * <li>neither T nor any relation of A depends on R, directly or through other rules, and no rule on which they depend
 * has an atom with a variable predicate or class.</li>
 * </ol>
 * Then, in every world, R(e, C) holds exactly when some fact P(e, c) of a relation P in A holds and c = C or the edges
 * of T present in the world contain a path from c to C. This is reachability from a new vertex e* with an arc to every
 * such c, in the graph of the closure edges of T ({@link org.probmat.closure.ClosureLineage}); an asserted fact R(e, C)
 * is one more alternative. Wikidata's class memberships ({@code stated ⊑ memberOf}, {@code stated ∘ up ⊑ memberOf},
 * up transitive) and GO's propagated annotations have this form.
 */
public final class ReachRelations {
    private ReachRelations() {}

    /**
     * A reach relation.
     *
     * @param relation the name of R in plans.json
     * @param node the predicate of R
     * @param arcs the predicates of the first-edge relations A
     * @param transitive the predicate of T
     */
    public record Shape(String relation, Node node, Set<Node> arcs, Node transitive) {}

    /** The key of an atom with a variable predicate, or an rdf:type atom with a variable class. */
    private static final Node ANY = NodeFactory.createURI("urn:probmat:internal:any-relation");

    /** The reach relations of the rules, by name; empty when no relation has the form. */
    public static Map<String, Shape> analyze(PlanSet plans, List<Rule> rules) {
        Map<Node, Relation> byNode = new HashMap<>();
        for (Relation r : plans.relations().values()) {
            if (r.arity() == 2) byNode.put(r.node(), r);
        }
        Map<Node, Set<Node>> dependsOn = new HashMap<>();
        Map<Node, java.util.List<Rule>> rulesOf = new HashMap<>();
        boolean anyHead = false;
        for (Rule rule : rules) {
            Set<Node> body = new HashSet<>();
            for (ClauseEntry c : rule.getBody()) {
                if (c instanceof TriplePattern tp) body.add(key(tp));
            }
            for (ClauseEntry h : rule.getHead()) {
                if (!(h instanceof TriplePattern tp)) continue;
                Node k = key(tp);
                anyHead |= k.equals(ANY);
                dependsOn.computeIfAbsent(k, x -> new HashSet<>()).addAll(body);
                rulesOf.computeIfAbsent(k, x -> new java.util.ArrayList<>()).add(rule);
            }
        }
        Map<String, Shape> out = new LinkedHashMap<>();
        if (anyHead) return out;
        for (Relation r : plans.relations().values()) {
            if (r.arity() != 2 || r.kind() != Kind.LINEAGE || r.transitive()) continue;
            Shape s = shape(r, rulesOf.getOrDefault(r.node(), List.of()), byNode);
            if (s == null) continue;
            boolean independent = !dependsOn(s.transitive(), r.node(), dependsOn);
            for (Node p : s.arcs()) independent &= !dependsOn(p, r.node(), dependsOn);
            if (independent) out.put(r.name(), s);
        }
        return out;
    }

    /** The shape of R from its rules, or null when some rule has another form. */
    private static Shape shape(Relation r, List<Rule> rules, Map<Node, Relation> byNode) {
        Set<Node> direct = new LinkedHashSet<>();
        Set<Node> chain = new LinkedHashSet<>();
        Node transitive = null;
        if (rules.isEmpty()) return null;
        for (Rule rule : rules) {
            for (ClauseEntry h : rule.getHead()) {
                if (!(h instanceof TriplePattern head) || !key(head).equals(r.node())) continue;
                Node x = head.getSubject();
                Node z = head.getObject();
                if (!head.getPredicate().equals(r.node()) || !x.isVariable() || !z.isVariable() || x.equals(z)) return null;
                ClauseEntry[] body = rule.getBody();
                for (ClauseEntry c : body) {
                    if (!(c instanceof TriplePattern tp) || !binary(tp)) return null;
                }
                if (body.length == 1) {
                    TriplePattern p = (TriplePattern) body[0];
                    if (!p.getSubject().equals(x) || !p.getObject().equals(z) || p.getPredicate().equals(r.node())) {
                        return null;
                    }
                    direct.add(p.getPredicate());
                } else if (body.length == 2) {
                    TriplePattern first = null;
                    TriplePattern rest = null;
                    for (ClauseEntry c : body) {
                        TriplePattern tp = (TriplePattern) c;
                        if (tp.getSubject().equals(x)) first = tp;
                        else if (tp.getObject().equals(z)) rest = tp;
                    }
                    if (first == null || rest == null || first == rest) return null;
                    Node y = first.getObject();
                    if (!y.isVariable() || y.equals(x) || y.equals(z) || !rest.getSubject().equals(y)) return null;
                    Relation t = byNode.get(rest.getPredicate());
                    if (t == null || t.kind() != Kind.CLOSURE || !t.transitive()) return null;
                    if (transitive != null && !transitive.equals(t.node())) return null;
                    transitive = t.node();
                    Node p = first.getPredicate();
                    if (p.equals(r.node()) || p.equals(transitive)) return null;
                    chain.add(p);
                } else {
                    return null;
                }
            }
        }
        if (transitive == null || !chain.equals(direct)) return null;
        return new Shape(r.name(), r.node(), Set.copyOf(chain), transitive);
    }

    /** An atom p(s, o) with a constant predicate other than rdf:type and two variables. */
    private static boolean binary(TriplePattern tp) {
        return tp.getPredicate().isURI() && !RDF.type.asNode().equals(tp.getPredicate())
                && tp.getSubject().isVariable() && tp.getObject().isVariable();
    }

    /** The relation of an atom: its predicate, or its class for rdf:type; ANY when that is a variable. */
    private static Node key(TriplePattern tp) {
        Node p = tp.getPredicate();
        if (RDF.type.asNode().equals(p)) return tp.getObject().isURI() ? tp.getObject() : ANY;
        return p.isURI() ? p : ANY;
    }

    /** Whether `from` depends on `target` (or on an atom with a variable relation) through the rules. */
    private static boolean dependsOn(Node from, Node target, Map<Node, Set<Node>> dependsOn) {
        Set<Node> seen = new HashSet<>(List.of(from));
        Deque<Node> todo = new ArrayDeque<>(List.of(from));
        while (!todo.isEmpty()) {
            for (Node b : dependsOn.getOrDefault(todo.pop(), Set.of())) {
                if (b.equals(target) || b.equals(ANY)) return true;
                if (seen.add(b)) todo.push(b);
            }
        }
        return false;
    }
}
