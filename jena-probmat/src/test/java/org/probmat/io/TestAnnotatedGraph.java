package org.probmat.io;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.StringReader;
import java.util.List;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.riot.Lang;
import org.apache.jena.riot.RDFParser;
import org.apache.jena.shared.AddDeniedException;
import org.apache.jena.shared.DeleteDeniedException;
import org.apache.jena.sparql.graph.GraphFactory;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;

public class TestAnnotatedGraph {
    static final String EX = "http://ex.org/o#";
    static final String PREFIXES = "@prefix : <" + EX + "> . @prefix pm: <http://ex.org/probmat#> .\n";

    static Node n(String local) {
        return NodeFactory.createURI(EX + local);
    }

    static Graph parse(String ttl) {
        Graph g = GraphFactory.createDefaultGraph();
        RDFParser.create().source(new StringReader(PREFIXES + ttl)).lang(Lang.TURTLE).parse(g);
        return g;
    }

    @Test
    public void readsReifierAnnotationsAndCertainFacts() {
        AnnotatedGraph a = AnnotatedGraph.of(parse("""
                :a :p :b . << :a :p :b >> pm:prob 0.25 .
                :a :q :c .
                :c a :C . << :c a :C >> pm:prob 1.0 .
                """), AnnotatedGraph.PROB);
        Triple apb = Triple.create(n("a"), n("p"), n("b"));
        Triple aqc = Triple.create(n("a"), n("q"), n("c"));
        Triple cC = Triple.create(n("c"), RDF.type.asNode(), n("C"));
        assertEquals(3, a.asserted().size());
        assertEquals(0.25, a.probability(apb));
        assertEquals(Set.of(apb), a.uncertain());
        assertEquals(Set.of(aqc, cC), a.certain());
        assertEquals(Set.of(aqc), a.unannotated());
        assertEquals(List.of(2, 0), a.annotationCounts());
        assertTrue(a.isCertain(aqc));
    }

    @Test
    public void readsTripleTermsInSubjectPosition() {
        Graph g = GraphFactory.createDefaultGraph();
        Triple t = Triple.create(n("a"), n("p"), n("b"));
        g.add(t);
        g.add(Triple.create(NodeFactory.createTripleTerm(t), AnnotatedGraph.PROB, NodeFactory.createLiteralDT("0.5",
                org.apache.jena.datatypes.xsd.XSDDatatype.XSDdecimal)));
        AnnotatedGraph a = AnnotatedGraph.of(g, AnnotatedGraph.PROB);
        assertEquals(1, a.asserted().size());
        assertEquals(0.5, a.probability(t));
        assertEquals(List.of(0, 1), a.annotationCounts());
    }

    @Test
    public void rejectsAnnotationsOfUnassertedTriples() {
        assertThrows(IllegalArgumentException.class,
                () -> AnnotatedGraph.of(parse("<< :a :p :b >> pm:prob 0.5 ."), AnnotatedGraph.PROB));
    }

    @Test
    public void rejectsProbabilitiesOutsideTheUnitInterval() {
        assertThrows(IllegalArgumentException.class,
                () -> AnnotatedGraph.of(parse(":a :p :b . << :a :p :b >> pm:prob 0.0 ."), AnnotatedGraph.PROB));
        assertThrows(IllegalArgumentException.class,
                () -> AnnotatedGraph.of(parse(":a :p :b . << :a :p :b >> pm:prob 1.5 ."), AnnotatedGraph.PROB));
    }

    @Test
    public void rejectsConflictingAnnotations() {
        assertThrows(IllegalArgumentException.class, () -> AnnotatedGraph.of(parse("""
                :a :p :b . << :a :p :b >> pm:prob 0.5 . << :a :p :b >> pm:prob 0.6 .
                """), AnnotatedGraph.PROB));
    }

    @Test
    public void assertedFactsAndPlanAnnotationsAreImmutableSnapshots() {
        Triple fact = Triple.create(n("a"), n("p"), n("b"));
        Triple extra = Triple.create(n("c"), n("p"), n("d"));
        for (String mode : List.of("A", "B", "mixed", "duplicates")) {
            Graph input = GraphFactory.createDefaultGraph();
            input.add(fact);
            Node term = NodeFactory.createTripleTerm(fact);
            Node probability = NodeFactory.createLiteralDT("0.5",
                    org.apache.jena.datatypes.xsd.XSDDatatype.XSDdecimal);
            if (!mode.equals("B")) {
                Node reifier = NodeFactory.createBlankNode();
                input.add(Triple.create(reifier, RDF.reifies.asNode(), term));
                input.add(Triple.create(reifier, AnnotatedGraph.PROB, probability));
            }
            if (!mode.equals("A")) {
                input.add(Triple.create(term, AnnotatedGraph.PROB, probability));
            }
            if (mode.equals("duplicates")) {
                Node reifier = NodeFactory.createBlankNode();
                input.add(Triple.create(reifier, RDF.reifies.asNode(), term));
                input.add(Triple.create(reifier, AnnotatedGraph.PROB, probability));
            }
            AnnotatedGraph annotated = AnnotatedGraph.of(input, AnnotatedGraph.PROB);
            input.clear();
            input.add(extra);
            assertEquals(1, annotated.asserted().size(), mode);
            assertTrue(annotated.asserted().contains(fact), mode);
            assertFalse(annotated.asserted().contains(extra), mode);
            assertEquals(0.5, annotated.probability(fact), mode);
            Graph normalized = annotated.planGraph();
            for (Graph view : List.of(annotated.asserted(), normalized)) {
                assertFalse(view.getCapabilities().addAllowed());
                assertFalse(view.getCapabilities().deleteAllowed());
                assertThrows(AddDeniedException.class, () -> view.add(extra));
                assertThrows(DeleteDeniedException.class, () -> view.delete(fact));
                assertThrows(DeleteDeniedException.class, view::clear);
                var it = view.find();
                try {
                    it.next();
                    assertThrows(UnsupportedOperationException.class, it::remove);
                } finally {
                    it.close();
                }
                view.close();
                assertTrue(view.contains(fact));
            }
            assertSame(normalized, annotated.planGraph());
            AnnotatedGraph roundTrip = AnnotatedGraph.of(normalized, AnnotatedGraph.PROB);
            assertEquals(1, roundTrip.asserted().size());
            assertEquals(0.5, roundTrip.probability(fact));
            assertEquals(List.of(1, 0), roundTrip.annotationCounts());
        }
    }
}
