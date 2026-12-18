package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.*;

import java.math.BigDecimal;
import java.util.*;
import java.util.concurrent.atomic.AtomicInteger;

import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;
import org.probmat.prob.Estimate;
import org.probmat.prob.NotComputed;

public class TestClosureLimits {
    @Test
    void largeProductsStopBeforeAllocatingCandidates() {
        Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
        for (int edge = 0; edge < 2; edge++) {
            Set<Set<Triple>> clauses = new LinkedHashSet<>();
            for (int i = 0; i < 1200; i++) clauses.add(Set.of(TestClosureFallback.triple("v" + edge + "_" + i, "token", "t")));
            edges.put(TestClosureFallback.triple("v" + edge, "P", "v" + (edge + 1)), clauses);
        }
        ClosureLineage lineage = new ClosureLineage(false, edges);
        assertThrows(NotComputed.class, () -> lineage.lineage(TestClosureFallback.node("v0"), TestClosureFallback.node("v2")));
    }

    @Test
    void certainPathsAreTrueEvenAcrossLargeBlocks() {
        // A dense grid of certain edges forms one block far above TwoTerminal.MAX_BLOCK_EDGES; one uncertain edge leaves it.
        Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
        int n = 40;
        for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) {
            if (c + 1 < n) edges.put(TestClosureFallback.triple("g" + r + "_" + c, "P", "g" + r + "_" + (c + 1)), Set.of(Set.of()));
            if (r + 1 < n) edges.put(TestClosureFallback.triple("g" + r + "_" + c, "P", "g" + (r + 1) + "_" + c), Set.of(Set.of()));
            if (r > 0 && c > 0) edges.put(TestClosureFallback.triple("g" + r + "_" + c, "P", "g" + (r - 1) + "_" + (c - 1)), Set.of(Set.of()));
        }
        Triple out = TestClosureFallback.triple("g0_0", "P", "x");
        edges.put(out, Set.of(Set.of(out)));
        ClosureLineage lineage = new ClosureLineage(false, edges);
        java.util.function.ToDoubleFunction<Set<Set<Triple>>> probability = clauses -> clauses.contains(Set.of()) ? 1.0 : .5;
        assertEquals(Set.of(Set.of()), lineage.lineage(TestClosureFallback.node("g0_0"), TestClosureFallback.node("g39_39")));
        assertEquals(1.0, lineage.reliability(TestClosureFallback.node("g0_0"), TestClosureFallback.node("g39_39"), probability).orElseThrow());
        assertEquals(1.0, lineage.reliabilityEstimate(TestClosureFallback.node("g0_0"), TestClosureFallback.node("g39_39"), probability)
                .orElseThrow().lower());
        // A pair that needs the uncertain edge still goes through the block check.
        assertThrows(NotComputed.class, () -> lineage.lineage(TestClosureFallback.node("g39_39"), TestClosureFallback.node("x")));
    }

    @Test
    void failedPreparationCanBeRetried() {
        Triple edge = TestClosureFallback.triple("a", "P", "b");
        ClosureLineage lineage = new ClosureLineage(false, Map.of(edge, Set.of(Set.of(edge))));
        AtomicInteger attempts = new AtomicInteger();
        java.util.function.ToDoubleFunction<Set<Set<Triple>>> probability = clauses -> {
            if (attempts.incrementAndGet() <= 2) throw new NotComputed("edge budget");
            return .5;
        };
        for (int i = 0; i < 2; i++) assertThrows(NotComputed.class,
                () -> lineage.reliability(edge.getSubject(), edge.getObject(), probability));
        assertEquals(.5, lineage.reliabilityEstimate(edge.getSubject(), edge.getObject(), probability).orElseThrow().lower());
        assertEquals(.5, lineage.reliability(edge.getSubject(), edge.getObject(), probability).orElseThrow());
        assertEquals(3, attempts.get());
    }

    @Test
    void boundsContainTinyAndOrdinaryProbabilitiesWithoutATolerance() {
        int[][] edges = {{0, 1}, {1, 3}, {0, 2}, {2, 3}};
        for (double probability : new double[] {1e-200, 1e-160, .1, .99}) {
            double[] p = new double[4]; Arrays.fill(p, probability);
            BigDecimal q = new BigDecimal(probability);
            BigDecimal expected = q.pow(2).multiply(BigDecimal.valueOf(2)).subtract(q.pow(4));
            Estimate estimate = new BlockBounds(edges, true, p).bounds(0, 3, 2, 1000);
            assertTrue(new BigDecimal(estimate.lower()).compareTo(expected) <= 0, estimate.toString());
            assertTrue(new BigDecimal(estimate.upper()).compareTo(expected) >= 0, estimate.toString());
            assertTrue(estimate.upper() > 0);
        }
    }

    @Test
    void backendBoundsPreservePositiveUnderflow() {
        List<int[]> edges = new ArrayList<>();
        for (int r = 0; r < 5; r++) for (int c = 0; c < 5; c++) {
            int v = r * 5 + c;
            if (r < 4) edges.add(new int[]{v, v + 5});
            if (c < 4) edges.add(new int[]{v, v + 1});
        }
        double[] p = new double[edges.size()]; Arrays.fill(p, 1e-200);
        String old = System.getProperty("probmat.counter");
        System.setProperty("probmat.counter", "none");
        try {
            Estimate estimate = new TwoTerminal(25, edges.toArray(new int[0][]), false).reliabilityEstimate(0, 24, p);
            assertTrue(estimate.method() != Estimate.Method.EXACT, estimate.toString());
            assertTrue(estimate.upper() > 0);
            assertTrue(new BigDecimal(estimate.upper()).compareTo(new BigDecimal(p[0]).pow(8)) >= 0);
        } finally {
            if (old == null) System.clearProperty("probmat.counter");
            else System.setProperty("probmat.counter", old);
        }
    }
}
