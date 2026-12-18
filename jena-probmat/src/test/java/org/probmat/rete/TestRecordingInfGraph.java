package org.probmat.rete;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.InfGraph;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.shared.AddDeniedException;
import org.apache.jena.shared.DeleteDeniedException;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;

public class TestRecordingInfGraph {
    private static final String TYPE = "<" + RDF.type.getURI() + ">";

    private static Triple type(String subject, String cls) {
        return Triple.create(NodeFactory.createURI("urn:" + subject), RDF.type.asNode(),
                NodeFactory.createURI("urn:" + cls));
    }

    private static List<Rule> forward() {
        return Rule.parseRules("[f: (?x " + TYPE + " <urn:A>) -> (?x " + TYPE + " <urn:C>)]");
    }

    @Test
    public void recordingPreservesBackwardRulesAndForwardFirings() {
        List<Rule> rules = Rule.parseRules("[b: (?x " + TYPE + " <urn:B>) <- (?x " + TYPE + " <urn:A>)]\n"
                + "[f: (?x " + TYPE + " <urn:A>) -> (?x " + TYPE + " <urn:C>)]");
        assertTrue(rules.get(0).isBackward());
        assertTrue(RecordingInfGraph.withBuiltin(rules.get(0)).isBackward());
        Graph input = GraphMemFactory.createDefaultGraph();
        input.add(type("a", "A"));
        GenericRuleReasoner reasoner = new GenericRuleReasoner(rules);
        reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
        InfGraph stock = reasoner.bind(input);
        Set<Triple> expected = new HashSet<>(stock.find().toList());
        assertEquals(Set.of(type("a", "A"), type("a", "C")), expected);
        Boolean before = RecordingInfGraph.indexed;
        try {
            for (boolean indexed : List.of(false, true)) {
                RecordingInfGraph.indexed = indexed;
                for (boolean recording : List.of(false, true)) {
                    List<String> fired = new ArrayList<>();
                    FiringListener listener = recording ? (r, env, head, fresh) -> fired.add(r.getName()) : null;
                    RecordingInfGraph graph = RecordingInfGraph.create(rules, input, listener);
                    graph.seal();
                    assertEquals(expected, new HashSet<>(graph.find().toList()));
                    assertEquals(recording ? List.of("f") : List.of(), fired);
                }
            }
        } finally {
            RecordingInfGraph.indexed = before;
        }
    }

    @Test
    public void onlyConstructionDeductionsCanExtendTheSnapshot() {
        Graph input = GraphMemFactory.createDefaultGraph();
        input.add(type("a", "A"));
        List<Triple> fired = new ArrayList<>();
        RecordingInfGraph graph = RecordingInfGraph.create(forward(), input,
                (r, env, head, fresh) -> fired.add(head));
        input.clear();
        input.add(type("outside", "A"));
        graph.prepare();
        assertTrue(graph.contains(type("a", "C")));
        assertFalse(graph.contains(type("outside", "A")));
        assertThrows(AddDeniedException.class, () -> graph.add(type("b", "A")));
        assertThrows(DeleteDeniedException.class, () -> graph.delete(type("a", "A")));
        graph.addDeductions(List.of(type("b", "A")));
        assertTrue(graph.contains(type("b", "C")), "closure deductions still trigger rules");
        assertFalse(graph.getRawGraph().contains(type("b", "A")));
        graph.seal();
        int callbacks = fired.size();
        Set<Triple> expected = new HashSet<>(graph.find().toList());
        assertThrows(IllegalStateException.class, () -> graph.addDeductions(List.of(type("c", "A"))));
        assertThrows(IllegalStateException.class, () -> graph.addDeduction(type("c", "A")));
        assertThrows(IllegalStateException.class, () -> graph.silentAdd(type("c", "A")));
        assertThrows(IllegalStateException.class, () -> graph.rebind(input));
        assertThrows(IllegalStateException.class, graph::rebind);
        assertThrows(UnsupportedOperationException.class, graph::reset);
        assertThrows(IllegalStateException.class, () -> graph.setRuleStore(null));
        assertThrows(IllegalStateException.class, () -> graph.setFunctorFiltering(false));
        for (Graph view : List.of(graph, graph.getRawGraph(), graph.getDeductionsGraph(),
                graph.getCurrentDeductionsGraph())) {
            assertFalse(view.getCapabilities().addAllowed());
            assertFalse(view.getCapabilities().deleteAllowed());
            assertThrows(AddDeniedException.class, () -> view.add(type("c", "A")));
            assertThrows(DeleteDeniedException.class, () -> view.delete(type("a", "A")));
            assertThrows(DeleteDeniedException.class, view::clear);
            assertThrows(DeleteDeniedException.class, () -> view.remove(Node.ANY, Node.ANY, Node.ANY));
            assertNoRemoval(view.find());
        }
        assertNoRemoval(graph.findDataMatches(Node.ANY, Node.ANY, Node.ANY));
        assertNoRemoval(graph.find(new TriplePattern(Node.ANY, Node.ANY, Node.ANY)));
        graph.getRawGraph().close();
        graph.getDeductionsGraph().close();
        graph.seal();
        graph.prepare();
        assertEquals(expected, new HashSet<>(graph.find().toList()));
        assertEquals(callbacks, fired.size(), "rejected updates must not emit positive firings");
    }

    private static void assertNoRemoval(ExtendedIterator<Triple> it) {
        try {
            assertTrue(it.hasNext());
            it.next();
            assertThrows(UnsupportedOperationException.class, it::remove);
        } finally {
            it.close();
        }
    }
}
