package org.probmat.plan;

import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.probmat.plan.PlanSet.GuardPattern;

/**
 * The data guards of {@link Guards} without SPARQL: an individual a violates a pattern when an uncertain edge S(u, v)
 * of the inverted property with u different from v joins an individual u that a links to through the first link and
 * an individual v that a links to through the second. For every link and direction an index maps each end x to the individuals that link to x, so the
 * violators of a pattern are the union, over the S edges (u, v), of the intersection of the entries of u and v. The
 * indexes are built over the materialized graph, as the SPARQL guard reads it, and shared by the patterns of all
 * guards that use the same link.
 */
public final class IndexGuards {
    private final String namespace;
    private final Graph materialized;
    private final Map<String, Map<Node, Set<Node>>> indexes = new HashMap<>();
    private final java.util.function.Predicate<Triple> certain;

    public IndexGuards(String namespace, Graph materialized) {
        this(namespace, materialized, t -> false);
    }

    /** Index guards that skip the edges for which certain holds. */
    public IndexGuards(String namespace, Graph materialized, java.util.function.Predicate<Triple> certain) {
        this.namespace = namespace;
        this.materialized = materialized;
        this.certain = certain;
    }

    /** The individuals that violate at least one of the patterns. */
    public Set<Node> violators(List<GuardPattern> patterns) {
        Set<Node> out = new LinkedHashSet<>();
        for (GuardPattern p : patterns) {
            Map<Node, Set<Node>> byU = index(p.linkU(), p.outgoingU());
            Map<Node, Set<Node>> byV = index(p.linkV(), p.outgoingV());
            if (byU.isEmpty() || byV.isEmpty()) {
                continue;
            }
            ExtendedIterator<Triple> edges = materialized.find(Node.ANY, node(p.inverted()), Node.ANY);
            while (edges.hasNext()) {
                Triple e = edges.next();
                if (e.getSubject().equals(e.getObject()) || certain.test(e)) {
                    continue;
                }
                Set<Node> au = byU.get(e.getSubject());
                if (au == null) {
                    continue;
                }
                Set<Node> av = byV.get(e.getObject());
                if (av == null) {
                    continue;
                }
                Set<Node> small = au.size() <= av.size() ? au : av;
                Set<Node> large = small == au ? av : au;
                for (Node a : small) {
                    if (large.contains(a)) {
                        out.add(a);
                    }
                }
            }
        }
        return out;
    }

    /**
     * For an outgoing link, the subjects a of the triples link(a, x) keyed by x; for an incoming one, the objects a of
     * the triples link(x, a) keyed by x.
     */
    private Map<Node, Set<Node>> index(String link, boolean outgoing) {
        return indexes.computeIfAbsent(link + (outgoing ? ">" : "<"), k -> {
            Map<Node, Set<Node>> m = new HashMap<>();
            ExtendedIterator<Triple> it = materialized.find(Node.ANY, node(link), Node.ANY);
            while (it.hasNext()) {
                Triple t = it.next();
                Node a = outgoing ? t.getSubject() : t.getObject();
                Node x = outgoing ? t.getObject() : t.getSubject();
                m.computeIfAbsent(x, y -> new HashSet<>()).add(a);
            }
            return m;
        });
    }

    private Node node(String local) {
        return NodeFactory.createURI(org.probmat.planner.RuleModel.iri(namespace, local));
    }
}
