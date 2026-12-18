package org.probmat.lineage;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.List;
import java.util.Set;

import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;

public class TestLineageLimits {
    private static Triple triple(int i) {
        return Triple.create(NodeFactory.createURI("urn:s:" + i), NodeFactory.createURI("urn:p"),
                NodeFactory.createURI("urn:o"));
    }

    private static int index(Triple t) {
        return Integer.parseInt(t.getSubject().getURI().substring(6));
    }

    private static LineageRecorder product(int n, boolean same) {
        LineageRecorder rec = new LineageRecorder(LineageScope.all());
        for (int i = 0; i < 2 * n + 4; i++) {
            rec.dictionary().id(triple(i));
        }
        for (int i = 0; i < n; i++) {
            rec.log().append(2 * n, 0, new int[] {i}, 1);
            rec.log().append(2 * n + 1, 1, new int[] {same ? i : n + i}, 1);
        }
        rec.log().append(2 * n + 2, 2, new int[] {2 * n, 2 * n + 1}, 2);
        rec.log().append(2 * n + 3, 3, new int[] {2 * n + 2}, 1);
        rec.freeze();
        return rec;
    }

    private static void withBudget(String property, String value, Runnable test) {
        String old = System.getProperty(property);
        try {
            System.setProperty(property, value);
            test.run();
        } finally {
            if (old == null) {
                System.clearProperty(property);
            } else {
                System.setProperty(property, old);
            }
        }
    }

    @Test
    public void largeProductsStopBeforeAllocatingAllCandidates() {
        int n = 1800;
        LineageDnf dnf = LineageDnf.build(product(n, false), t -> index(t) < 2 * n, null, 65536);
        assertTrue(dnf.isComplete(triple(2 * n)));
        assertTrue(dnf.isComplete(triple(2 * n + 1)));
        assertFalse(dnf.isComplete(triple(2 * n + 2)));
        assertFalse(dnf.isComplete(triple(2 * n + 3)));
        assertEquals(1, dnf.resourceLimited());
        assertEquals(1, dnf.capped());
    }

    @Test
    public void theTermCapAppliesAfterAbsorption() {
        int n = 3;
        LineageDnf dnf = LineageDnf.build(product(n, true), t -> index(t) < 2 * n, null, n);
        assertTrue(dnf.isComplete(triple(2 * n + 2)));
        assertEquals(n, dnf.terms(triple(2 * n + 2)).size());
        assertEquals(dnf.clauses(triple(2 * n)), dnf.clauses(triple(2 * n + 2)));
        assertEquals(0, dnf.capped());
    }

    @Test
    public void smallProductsStillReportTheFinalTermCap() {
        int n = 20;
        LineageDnf dnf = LineageDnf.build(product(n, false), t -> index(t) < 2 * n, null, 256);
        assertFalse(dnf.isComplete(triple(2 * n + 2)));
        assertEquals(1, dnf.capped());
        assertEquals(0, dnf.resourceLimited());
    }

    @Test
    public void workAndAllocationBudgetsAreIndependentOfTheTermCap() {
        for (String property : List.of("probmat.lineageMaxWork", "probmat.lineageMaxBytes")) {
            withBudget(property, property.endsWith("Work") ? "100" : "8192", () -> {
                int n = 20;
                LineageDnf dnf = LineageDnf.build(product(n, false), t -> index(t) < 2 * n, null, 65536);
                assertTrue(dnf.isComplete(triple(2 * n)));
                assertFalse(dnf.isComplete(triple(2 * n + 2)));
                assertFalse(dnf.isComplete(triple(2 * n + 3)));
                assertEquals(1, dnf.resourceLimited());
            });
        }
    }

    @Test
    public void externalTermsAlsoRespectTheExpansionBudget() {
        withBudget("probmat.lineageMaxWork", "1", () -> {
            LineageRecorder rec = new LineageRecorder(LineageScope.all());
            rec.dictionary().id(triple(0));
            rec.freeze();
            LineageDnf dnf = LineageDnf.build(rec, t -> false,
                    t -> Set.of(Set.of(triple(1)), Set.of(triple(2))), t -> true, 65536);
            assertFalse(dnf.isComplete(triple(0)));
            assertEquals(1, dnf.resourceLimited());
        });
    }
}
