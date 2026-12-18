package org.probmat.plan;

import java.net.URI;
import java.net.URISyntaxException;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Predicate;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;

/** Evaluates one two-branch CollisionGuards query over the materialized graph. */
public final class BatchedNestedGuard {
    private BatchedNestedGuard() {}

    // Match the complete generated query, including all sameTerm tests and the second witness pattern.
    // The three IRIs are parameters, independent of the ontology. A change to the renderer is safe:
    // any unrecognized spelling continues through ARQ.
    private static final String PREFIX = "PREFIX pm: <http://ex.org/probmat#>\n"
            + "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n"
            + "SELECT DISTINCT ?a ?fs ?fp ?fo WHERE { { ?g2_u0 rdf:type ";
    private static final String TEMPLATE = PREFIX
            + "<%1$s> . ?g1y <%2$s> ?g2_u0 . ?g2y <%2$s> ?g2_u0 . ?a <%3$s> ?g1y . ?a <%3$s> ?g2y "
            + "FILTER(!sameTerm(?g1y, ?g2y) && !sameTerm(?g1y, ?a) && !sameTerm(?g2y, ?a)) "
            + "BIND(?g2_u0 AS ?fs) BIND(rdf:type AS ?fp) BIND(<%1$s> AS ?fo) } UNION { "
            + "?g2_u0 rdf:type <%1$s> . ?a <%2$s> ?g2_u0 . ?g2y <%2$s> ?g2_u0 . ?a <%3$s> ?g2y "
            + "FILTER(!sameTerm(?g2_u0, ?g2y) && !sameTerm(?g2_u0, ?a) && !sameTerm(?g2y, ?a)) "
            + "BIND(?g2_u0 AS ?fs) BIND(rdf:type AS ?fp) BIND(<%1$s> AS ?fo) } }\n";
    private static final Pattern HEAD = Pattern.compile("<([^<>]+)> \\. \\?g1y <([^<>]+)> \\?g2_u0 \\. "
            + "\\?g2y <\\2> \\?g2_u0 \\. \\?a <([^<>]+)>");

    /** Empty optional means unsupported. A present empty set means that every individual passed. */
    public static Optional<Set<Node>> tryEvaluate(String query, Graph graph, Predicate<Triple> certain) {
        if (!query.startsWith(PREFIX)) return Optional.empty();
        Matcher m = HEAD.matcher(query).region(PREFIX.length(), query.length());
        if (!m.lookingAt()) return Optional.empty();
        String type = m.group(1), inner = m.group(2), outer = m.group(3);
        if (!query.equals(TEMPLATE.formatted(type, inner, outer))) return Optional.empty();
        // ARQ resolves relative IRIs and decodes escaped ones. Never use their raw text as graph keys.
        try {
            if (!new URI(type).isAbsolute() || !new URI(inner).isAbsolute() || !new URI(outer).isAbsolute()) {
                return Optional.empty();
            }
        } catch (URISyntaxException invalid) {
            return Optional.empty();
        }
        return Optional.of(violators(graph, certain, NodeFactory.createURI(type),
                NodeFactory.createURI(inner), NodeFactory.createURI(outer)));
    }

    private static Set<Node> violators(Graph graph, Predicate<Triple> certain, Node type, Node inner, Node outer) {
        Map<Node, Set<Node>> leaves = new HashMap<>();
        var edges = graph.find(Node.ANY, inner, Node.ANY);
        try {
            while (edges.hasNext()) {
                Triple t = edges.next();
                Triple shared = Triple.create(t.getObject(), RDF.type.asNode(), type);
                if (graph.contains(shared) && !certain.test(shared)) {
                    leaves.computeIfAbsent(t.getSubject(), k -> new HashSet<>()).add(t.getObject());
                }
            }
        } finally {
            edges.close();
        }

        Set<Node> out = new HashSet<>();
        Map<Node, Map<Node, Node>> first = new HashMap<>();
        var links = graph.find(Node.ANY, outer, Node.ANY);
        try {
            while (links.hasNext()) {
                Triple t = links.next();
                Node root = t.getSubject(), witness = t.getObject();
                if (root.equals(witness) || out.contains(root)) continue;
                for (Node leaf : leaves.getOrDefault(witness, Set.of())) {
                    // First branch: distinct witnesses for the same (root, leaf).
                    Node other = first.computeIfAbsent(root, k -> new HashMap<>()).putIfAbsent(leaf, witness);
                    // Second branch: the root itself also has the inner edge to this leaf.
                    boolean viaRoot = !root.equals(leaf) && !witness.equals(leaf)
                            && leaves.getOrDefault(root, Set.of()).contains(leaf);
                    if (viaRoot || (other != null && !other.equals(witness))) {
                        out.add(root);
                        first.remove(root);
                        break;
                    }
                }
            }
        } finally {
            links.close();
        }
        return out;
    }
}
