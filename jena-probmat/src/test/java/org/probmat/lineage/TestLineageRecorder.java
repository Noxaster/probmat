package org.probmat.lineage;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.probmat.RunningExample.*;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.junit.jupiter.api.Test;
import org.probmat.rete.RecordingInfGraph;

public class TestLineageRecorder {

    public static LineageRecorder materialize(LineageScope scope, String rules, Graph data) {
        LineageRecorder rec = new LineageRecorder(scope);
        RecordingInfGraph inf = RecordingInfGraph.create(Rule.parseRules(rules), data, rec);
        inf.prepare();
        rec.freeze();
        return rec;
    }

    static Set<List<Triple>> bodies(LineageRecorder rec, Triple head) {
        DerivationLog log = rec.log();
        int id = rec.dictionary().lookup(head);
        Set<List<Triple>> result = new HashSet<>();
        if (id < 0) {
            return result;
        }
        for (int k = 0; k < log.derivationCount(id); k++) {
            int pos = log.derivation(id, k);
            List<Triple> body = new ArrayList<>();
            for (int i = 0; i < log.bodyLengthAt(pos); i++) {
                body.add(rec.dictionary().triple(log.bodyAt(pos, i)));
            }
            result.add(body);
        }
        return result;
    }

    @Test
    public void recordsOnlyTheRelationsInScope() {
        LineageRecorder employedOnly = materialize(LineageScope.of(List.of(Employed), List.of()), RULES, abox());
        assertEquals(2, employedOnly.log().firingCount());
        assertEquals(5, employedOnly.observedFirings());
        assertTrue(bodies(employedOnly, worksInDublin).isEmpty());

        LineageRecorder worksInOnly = materialize(LineageScope.of(List.of(), List.of(worksIn)), RULES, abox());
        assertEquals(2, worksInOnly.log().firingCount());

        LineageRecorder bottomOnly = materialize(LineageScope.of(List.of(), List.of(bot)), RULES, abox());
        assertEquals(1, bottomOnly.log().firingCount());

        LineageRecorder nothing = materialize(LineageScope.of(List.of(), List.of()), RULES, abox());
        assertEquals(0, nothing.log().firingCount());
        assertEquals(5, nothing.observedFirings());

        LineageRecorder everything = materialize(LineageScope.all(), RULES, abox());
        assertEquals(5, everything.log().firingCount());
    }

    @Test
    public void classAndPropertyKeysAreDistinct() {
        Triple propertyUse = Triple.create(alice, Employed, uni);
        LineageScope classScope = LineageScope.of(List.of(Employed), List.of());
        assertTrue(classScope.covers(employedAlice));
        assertFalse(classScope.covers(propertyUse));
        LineageScope propertyScope = LineageScope.of(List.of(), List.of(Employed));
        assertFalse(propertyScope.covers(employedAlice));
        assertTrue(propertyScope.covers(propertyUse));
    }

    @Test
    public void derivationsRoundTripByHead() {
        LineageRecorder rec = materialize(LineageScope.all(), RULES, abox());
        assertEquals(Set.of(List.of(worksInDublin), List.of(worksInIreland)), bodies(rec, employedAlice));
        assertEquals(Set.of(List.of(w, l1)), bodies(rec, worksInDublin));
        assertEquals(Set.of(List.of(w, l2)), bodies(rec, worksInIreland));
        assertEquals(Set.of(List.of(employedAlice, r)), bodies(rec, bottom));
        assertTrue(bodies(rec, w).isEmpty(), "asserted triples have no recorded derivation");
        int pos = rec.log().derivation(rec.dictionary().lookup(worksInDublin), 0);
        assertEquals("worksIn", rec.rule(rec.log().ruleAt(pos)).getName());
    }

    @Test
    public void compactEncodingStaysBelow32BytesPerDerivation() {
        int people = 5000;
        int orgs = 400;
        Graph data = GraphMemFactory.createDefaultGraph();
        for (int o = 0; o < orgs; o++) {
            for (int c = 0; c < 3; c++) {
                data.add(Triple.create(node("org" + o), locatedIn, node("city" + o + "_" + c)));
            }
        }
        for (int i = 0; i < people; i++) {
            data.add(Triple.create(node("p" + i), worksAt, node("org" + (i % orgs))));
            data.add(Triple.create(node("p" + i), worksAt, node("org" + ((i + 1) % orgs))));
        }
        LineageRecorder rec = materialize(LineageScope.all(), RULES, data);
        assertEquals(12L * people, rec.log().firingCount(), "6 worksIn and 6 Employed firings per person");
        double bytesPerDerivation = (double) rec.log().bytesUsed() / rec.log().firingCount();
        assertTrue(bytesPerDerivation <= 32.0, "bytes per derivation: " + bytesPerDerivation);
    }

    static org.apache.jena.graph.Node node(String local) {
        return NodeFactory.createURI(EX + local);
    }
}
