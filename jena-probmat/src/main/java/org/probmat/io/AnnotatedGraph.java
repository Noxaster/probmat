package org.probmat.io;

import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.sparql.graph.GraphFactory;
import org.apache.jena.vocabulary.RDF;

/**
 * A tuple-independent ABox read from RDF-star annotations.
 * <p>
 * Jena 5.5 parses {@code << s p o >> pm:prob v} as an RDF 1.2 reifier: {@code _:r rdf:reifies <<( s p o )>>} and
 * {@code _:r pm:prob v}. {@link #of} also accepts triple-term subjects constructed in a Graph; the Turtle parser
 * does not accept that representation in subject position.
 * The asserted triples are all triples of the source graph except the annotations, the {@code rdf:reifies} triples
 * and other triples about reifiers. Every annotation must refer to an asserted triple and give a probability in
 * (0, 1]. An asserted triple without an annotation is certain. Certain triples, with probability 1, are kept apart,
 * because the plans count them separately: the logarithm of 1 - p is undefined for p = 1.
 */
public final class AnnotatedGraph {
    /** The annotation property, {@code pm:prob}. */
    public static final Node PROB = NodeFactory.createURI("http://ex.org/probmat#prob");

    private static final Node REIFIES = RDF.reifies.asNode();

    private final Graph source;
    private final Graph asserted;
    private Graph planGraph;
    private final Map<Triple, Double> probability;
    private final Set<Triple> unannotated;
    private final int reifierAnnotations;
    private final int tripleTermAnnotations;

    private AnnotatedGraph(Graph source, Graph asserted, Map<Triple, Double> probability, Set<Triple> unannotated,
                           int reifierAnnotations, int tripleTermAnnotations) {
        this.source = source;
        this.asserted = ReadOnlyGraph.owned(asserted);
        this.probability = probability;
        this.unannotated = unannotated;
        this.reifierAnnotations = reifierAnnotations;
        this.tripleTermAnnotations = tripleTermAnnotations;
    }

    /** Read a file or URL in any RDF syntax that Jena parses, with {@link #PROB} as the annotation property. */
    public static AnnotatedGraph read(String fileOrUrl) {
        return of(RDFDataMgr.loadGraph(fileOrUrl), PROB);
    }

    public static AnnotatedGraph of(Graph source, Node probProperty) {
        Map<Node, Triple> reified = new HashMap<>();
        for (Triple t : source.find(Node.ANY, REIFIES, Node.ANY).toList()) {
            if (!t.getObject().isTripleTerm()) {
                throw new IllegalArgumentException("rdf:reifies without a triple term: " + t);
            }
            Triple old = reified.put(t.getSubject(), t.getObject().getTriple());
            if (old != null && !old.equals(t.getObject().getTriple())) {
                throw new IllegalArgumentException("reifier " + t.getSubject() + " reifies two triples");
            }
        }
        Graph asserted = GraphFactory.createDefaultGraph();
        Map<Triple, Double> annotated = new LinkedHashMap<>();
        int viaReifier = 0;
        int viaTripleTerm = 0;
        for (Triple t : source.find().toList()) {
            Node s = t.getSubject();
            if (t.getPredicate().equals(probProperty)) {
                Triple target;
                if (s.isTripleTerm()) {
                    target = s.getTriple();
                    viaTripleTerm++;
                } else {
                    target = reified.get(s);
                    if (target == null) {
                        throw new IllegalArgumentException("annotation on a node that reifies no triple: " + t);
                    }
                    viaReifier++;
                }
                double p = parseProbability(t);
                Double old = annotated.put(target, p);
                if (old != null && old != p) {
                    throw new IllegalArgumentException("two probabilities for " + target + ": " + old + " and " + p);
                }
            } else if (!t.getPredicate().equals(REIFIES) && !reified.containsKey(s) && !s.isTripleTerm()) {
                asserted.add(t);
            }
        }
        for (Triple t : annotated.keySet()) {
            if (!asserted.contains(t)) {
                throw new IllegalArgumentException("annotation of a triple that is not asserted: " + t);
            }
        }
        Map<Triple, Double> probability = new LinkedHashMap<>();
        Set<Triple> unannotated = new LinkedHashSet<>();
        for (Triple t : asserted.find().toList()) {
            Double p = annotated.get(t);
            if (p == null) {
                unannotated.add(t);
                p = 1.0;
            }
            probability.put(t, p);
        }
        return new AnnotatedGraph(source, asserted, Collections.unmodifiableMap(probability),
                Collections.unmodifiableSet(unannotated), viaReifier, viaTripleTerm);
    }

    /** Add fixed ontology assertions and identity facts over the finite input vocabulary. */
    public AnnotatedGraph withOntology(List<Triple> background) {
        asserted.find().forEachRemaining(t -> {
            for (Node n : List.of(t.getSubject(), t.getPredicate(), t.getObject())) {
                if (n.isURI() && n.getURI().startsWith("urn:probmat:internal:")) {
                    throw new IllegalArgumentException("Reserved internal IRI in input: " + n);
                }
            }
        });
        Graph data = GraphFactory.createDefaultGraph();
        asserted.find().forEachRemaining(data::add);
        background.forEach(data::add);
        Set<Node> names = new LinkedHashSet<>();
        data.find().forEachRemaining(t -> {
            for (Node n : List.of(t.getSubject(), t.getPredicate(), t.getObject())) {
                if (n.isURI() || n.isBlank()) names.add(n);
            }
        });
        Set<Triple> fixed = new LinkedHashSet<>(background);
        Node same = NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs");
        Node thing = NodeFactory.createURI("http://www.w3.org/2002/07/owl#Thing");
        for (Node n : names) {
            fixed.add(Triple.create(n, same, n));
            fixed.add(Triple.create(n, RDF.type.asNode(), thing));
        }
        data.close();
        return withCertain(List.copyOf(fixed));
    }

    /** Add deterministic consequences while retaining original uncertain event identities. */
    public AnnotatedGraph withCertain(List<Triple> fixed) {
        Graph data = GraphFactory.createDefaultGraph();
        asserted.find().forEachRemaining(data::add);
        Map<Triple, Double> probabilities = new LinkedHashMap<>(probability);
        fixed.forEach(t -> { data.add(t); probabilities.put(t, 1.0); });
        Set<Triple> certainUnannotated = new LinkedHashSet<>(unannotated);
        certainUnannotated.addAll(fixed);
        return new AnnotatedGraph(source, data, Collections.unmodifiableMap(probabilities),
                Collections.unmodifiableSet(certainUnannotated), reifierAnnotations, tripleTermAnnotations);
    }

    private static double parseProbability(Triple t) {
        Node o = t.getObject();
        if (!o.isLiteral()) {
            throw new IllegalArgumentException("probability is not a literal: " + t);
        }
        double p;
        try {
            p = Double.parseDouble(o.getLiteralLexicalForm());
        } catch (NumberFormatException e) {
            throw new IllegalArgumentException("probability is not a number: " + t);
        }
        if (!(p > 0 && p <= 1)) {
            throw new IllegalArgumentException("probability outside (0, 1]: " + t);
        }
        return p;
    }

    /** The graph as parsed, with the original annotations. */
    public Graph source() {
        return source;
    }

    /** One RDF 1.2 reifier per asserted triple, using the annotation property of the generated plans. */
    public synchronized Graph planGraph() {
        if (planGraph == null) {
            Graph normalized = GraphFactory.createDefaultGraph();
            asserted.find().forEachRemaining(normalized::add);
            probability.forEach((triple, p) -> {
                Node reifier = NodeFactory.createBlankNode();
                normalized.add(Triple.create(reifier, REIFIES, NodeFactory.createTripleTerm(triple)));
                normalized.add(Triple.create(reifier, PROB, NodeFactory.createLiteralDT(Double.toString(p),
                        org.apache.jena.datatypes.xsd.XSDDatatype.XSDdouble)));
            });
            planGraph = ReadOnlyGraph.owned(normalized);
        }
        return planGraph;
    }

    /** The immutable asserted triples without the annotations. Materialization runs on this snapshot. */
    public Graph asserted() {
        return asserted;
    }

    /** The probability of an asserted triple. */
    public double probability(Triple t) {
        Double p = probability.get(t);
        if (p == null) {
            throw new IllegalArgumentException("not an asserted triple: " + t);
        }
        return p;
    }

    public boolean isAsserted(Triple t) {
        return probability.containsKey(t);
    }

    public boolean isCertain(Triple t) {
        return probability(t) == 1.0;
    }

    /** Every asserted triple with its probability, in source order. */
    public Map<Triple, Double> probabilities() {
        return probability;
    }

    public Set<Triple> certain() {
        Set<Triple> out = new LinkedHashSet<>();
        probability.forEach((t, p) -> {
            if (p == 1.0) {
                out.add(t);
            }
        });
        return out;
    }

    public Set<Triple> uncertain() {
        Set<Triple> out = new LinkedHashSet<>();
        probability.forEach((t, p) -> {
            if (p < 1.0) {
                out.add(t);
            }
        });
        return out;
    }

    /** The asserted triples without an annotation, which count as certain. */
    public Set<Triple> unannotated() {
        return unannotated;
    }

    /** The number of annotations read through reifiers and through triple terms in subject position. */
    public List<Integer> annotationCounts() {
        return List.of(reifierAnnotations, tripleTermAnnotations);
    }

    /** The annotated triples, a subset of the asserted ones. */
    public Set<Triple> annotated() {
        Set<Triple> out = new HashSet<>(probability.keySet());
        out.removeAll(unannotated);
        return out;
    }
}
