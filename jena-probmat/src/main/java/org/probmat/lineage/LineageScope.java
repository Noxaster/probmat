package org.probmat.lineage;

import java.util.Collection;
import java.util.HashSet;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;

/**
 * The relations whose derived triples need recorded lineage.
 * <p>
 * A triple (a, rdf:type, C) belongs to the unary relation C, and any other triple
 * (a, P, b) belongs to the binary relation P. Bottom is the triple (bot, bot, bot)
 * and belongs to the binary relation bot.
 */
public final class LineageScope {
    private final boolean all;
    private final Set<Node> classes;
    private final Set<Node> properties;

    private LineageScope(boolean all, Set<Node> classes, Set<Node> properties) {
        this.all = all;
        this.classes = classes;
        this.properties = properties;
    }

    /** The scope that records every derived triple. */
    public static LineageScope all() {
        return new LineageScope(true, Set.of(), Set.of());
    }

    /** The scope that records the given classes and properties. */
    public static LineageScope of(Collection<Node> classes, Collection<Node> properties) {
        return new LineageScope(false, new HashSet<>(classes), new HashSet<>(properties));
    }

    /** True if the unary relation c, the triples (x, rdf:type, c), is in the scope. */
    public boolean coversClass(Node c) {
        return all || classes.contains(c);
    }

    /** True if the relation of the triple is in the scope. */
    public boolean covers(Triple t) {
        if (all) {
            return true;
        }
        Node p = t.getPredicate();
        if (RDF.type.asNode().equals(p) && t.getObject().isURI()) {
            return classes.contains(t.getObject());
        }
        return properties.contains(p);
    }
}
