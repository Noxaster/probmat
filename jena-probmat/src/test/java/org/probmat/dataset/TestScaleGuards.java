package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.riot.RDFDataMgr;
import org.junit.jupiter.api.Test;
import org.probmat.RunningExample;
import org.probmat.closure.ClosureLineage;
import org.probmat.closure.TwoTerminal;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.LineageDnf;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.lineage.TestLineageRecorder;
import org.probmat.plan.PlanSet;
import org.probmat.prob.ExactDnf;
import org.probmat.prob.NotComputed;

/**
 * The limits and caches that let the engine run at scale: they must not change any value they compute, and
 * beyond them the engine reports the fact as not computed instead of hanging or crashing.
 */
public class TestScaleGuards {

    static double[] probabilities(Random rnd, int m) {
        double[] p = new double[m];
        for (int i = 0; i < m; i++) {
            p[i] = 0.05 + 0.9 * rnd.nextDouble();
        }
        return p;
    }

    @Test
    public void cachedReliabilityAgreesWithReliabilityOnRandomGraphs() {
        Random rnd = new Random(41);
        int pairs = 0;
        for (int g = 0; g < 300; g++) {
            int n = 3 + rnd.nextInt(5);
            int m = 2 + rnd.nextInt(10);
            boolean directed = rnd.nextBoolean();
            int[][] es = new int[m][];
            for (int i = 0; i < m; i++) {
                es[i] = new int[] {rnd.nextInt(n), rnd.nextInt(n)};
            }
            double[] p = probabilities(rnd, m);
            TwoTerminal cached = new TwoTerminal(n, es, directed);
            for (int s = 0; s < n; s++) {
                for (int t = 0; t < n; t++) {
                    if (s == t) {
                        assertEquals(new TwoTerminal(n, es, directed).selfReliability(s, p),
                                cached.selfReliabilityCached(s, p), 1e-12);
                        continue;
                    }
                    double expected = new TwoTerminal(n, es, directed).reliability(s, t, p);
                    assertEquals(expected, cached.reliabilityCached(s, t, p), 1e-12, "graph " + g + " pair " + s + "," + t);
                    assertEquals(expected, cached.reliabilityCached(s, t, p), 1e-12, "second call, from the cache");
                    pairs++;
                }
            }
        }
        assertTrue(pairs > 1000);
    }

    static int[][] cycle(int k) {
        int[][] es = new int[k][];
        for (int i = 0; i < k; i++) {
            es[i] = new int[] {i, (i + 1) % k};
        }
        return es;
    }

    @Test
    public void reducibleBlocksAreComputedRegardlessOfOriginalSize() {
        int big = TwoTerminal.MAX_BLOCK_EDGES + 10;
        double[] p = new double[big];
        java.util.Arrays.fill(p, 0.9);
        double bigHalf = Math.pow(0.9, big / 2.0);
        assertEquals(bigHalf + bigHalf - bigHalf * bigHalf,
                new TwoTerminal(big, cycle(big), false).reliabilityCached(0, big / 2, p), 1e-12);
        int k = 30;
        double[] q = new double[k];
        java.util.Arrays.fill(q, 0.9);
        double half = Math.pow(0.9, k / 2.0);
        assertEquals(1 - (1 - half) * (1 - half), new TwoTerminal(k, cycle(k), false).reliabilityCached(0, k / 2, q), 1e-12);
    }

    @Test
    public void aCoreAboveTheLimitIsNotComputed() {
        int rows = 5;
        int cols = 6;
        List<int[]> es = new ArrayList<>();
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                int v = r * cols + c;
                if (c + 1 < cols) {
                    es.add(new int[] {v, v + 1});
                }
                if (r + 1 < rows) {
                    es.add(new int[] {v, v + cols});
                }
            }
        }
        double[] p = new double[es.size()];
        java.util.Arrays.fill(p, 0.5);
        NotComputed e = assertThrows(NotComputed.class, () -> new TwoTerminal(rows * cols, es.toArray(new int[0][]), false)
                .reliabilityCached(0, rows * cols - 1, p));
        assertTrue(e.getMessage().contains("core"), e.getMessage());
    }

    static double enumerate(List<BitSet> terms, double[] p) {
        int n = p.length;
        double total = 0;
        for (int w = 0; w < (1 << n); w++) {
            double weight = 1;
            for (int v = 0; v < n; v++) {
                weight *= (w >> v & 1) != 0 ? p[v] : 1 - p[v];
            }
            boolean holds = false;
            for (BitSet t : terms) {
                boolean all = true;
                for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                    all &= (w >> v & 1) != 0;
                }
                holds |= all;
            }
            if (holds) {
                total += weight;
            }
        }
        return total;
    }

    @Test
    public void exactDnfAgreesWithEnumerationOnRandomFormulas() {
        Random rnd = new Random(43);
        for (int f = 0; f < 300; f++) {
            int n = 1 + rnd.nextInt(12);
            double[] p = probabilities(rnd, n);
            if (rnd.nextInt(4) == 0) {
                p[rnd.nextInt(n)] = 1.0;
            }
            List<BitSet> terms = new ArrayList<>();
            for (int k = 1 + rnd.nextInt(8); k > 0; k--) {
                BitSet t = new BitSet();
                for (int j = 1 + rnd.nextInt(3); j > 0; j--) {
                    t.set(rnd.nextInt(n));
                }
                terms.add(t);
            }
            assertEquals(enumerate(terms, p), ExactDnf.probability(terms, p), 1e-12, "formula " + f + " " + terms);
        }
    }

    @Test
    public void exactDnfGivesUpBeyondItsBudget() {
        List<BitSet> terms = new ArrayList<>();
        int n = 30;
        for (int i = 0; i + 2 < n; i++) {
            BitSet t = new BitSet();
            t.set(i);
            t.set(i + 1);
            t.set(i + 2);
            terms.add(t);
        }
        double[] p = new double[n];
        java.util.Arrays.fill(p, 0.5);
        assertThrows(NotComputed.class, () -> ExactDnf.probability(terms, p, 10));
        double unlimited = ExactDnf.probability(terms, p);
        assertTrue(unlimited > 0 && unlimited < 1);
    }

    @Test
    public void aLineageAboveTheCapIsIncompleteAndSoAreItsDependents() {
        LineageRecorder rec = TestLineageRecorder.materialize(LineageScope.all(), RunningExample.RULES,
                RunningExample.abox());
        Graph data = RunningExample.abox();
        LineageDnf capped = LineageDnf.build(rec, data::contains, null, 1);
        assertFalse(capped.isComplete(RunningExample.employedAlice));
        assertFalse(capped.isComplete(RunningExample.bottom));
        assertTrue(capped.capped() >= 1);
        assertTrue(capped.isComplete(RunningExample.worksInDublin));
        LineageDnf full = LineageDnf.build(rec, data::contains, null, 1 << 16);
        assertTrue(full.isComplete(RunningExample.employedAlice));
        assertEquals(0, full.capped());
    }

    static Node node(int i) {
        return NodeFactory.createURI("http://ex.org/o#v" + i);
    }

    @Test
    public void thePathLineageOfADenseGraphIsNotComputed() {
        Node p = NodeFactory.createURI("http://ex.org/o#p");
        Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
        for (int i = 0; i < 12; i++) {
            for (int j = i + 1; j < 12; j++) {
                Triple t = Triple.create(node(i), p, node(j));
                edges.put(t, Set.of(Set.of(t)));
            }
        }
        ClosureLineage cl = new ClosureLineage(true, edges);
        assertThrows(NotComputed.class, () -> cl.lineage(node(0), node(1)));
    }

    @Test
    public void thePathLineageAcrossALargeBlockIsNotComputedWithoutEnumeration() {
        Node p = NodeFactory.createURI("http://ex.org/o#p");
        int k = TwoTerminal.MAX_BLOCK_EDGES + 10;
        Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
        for (int i = 0; i < k; i++) {
            Triple t = Triple.create(node(i), p, node((i + 1) % k));
            edges.put(t, Set.of(Set.of(t)));
        }
        ClosureLineage cl = new ClosureLineage(true, edges);
        NotComputed e = assertThrows(NotComputed.class, () -> cl.lineage(node(0), node(k / 2)));
        assertTrue(e.getMessage().contains("block"), e.getMessage());
        Map<Triple, Set<Set<Triple>>> small = new LinkedHashMap<>();
        for (int i = 0; i < 6; i++) {
            Triple t = Triple.create(node(i), p, node((i + 1) % 6));
            small.put(t, Set.of(Set.of(t)));
        }
        assertEquals(2, new ClosureLineage(true, small).lineage(node(0), node(3)).size());
    }

    @Test
    public void theClosureFilterSkipsCoveredFiringsWithoutChangingAnyValue() {
        String old = System.getProperty("probmat.closureView");
        try {
            System.setProperty("probmat.closureView", "false");
            assertTrue(closureAndMixedValuesMatch() > 0, "fed closures: the closure family has firings on closure pairs");
            System.clearProperty("probmat.closureView");
            assertEquals(0, closureAndMixedValuesMatch(), "view closures: RETE sees no closure pair of sameHomeTown");
        } finally {
            if (old == null) {
                System.clearProperty("probmat.closureView");
            } else {
                System.setProperty("probmat.closureView", old);
            }
        }
    }

    /** Checks every fact of the closure and mixed families against truth.json and returns the skipped firings. */
    private static long closureAndMixedValuesMatch() {
        long skipped = 0;
        for (SmallDataset.Instance inst : SmallDataset.instances().stream()
                .filter(i -> i.family().equals("closure") || i.family().equals("mixed")).toList()) {
            ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                    AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
            assertFalse(e.closureFilterOff(), inst.toString());
            skipped += e.skippedByClosure();
            for (SmallDataset.Fact f : inst.truth().facts().values()) {
                assertEquals(f.pr(), e.probability(f.triple()), 1e-9, inst + " " + f.triple());
            }
        }
        return skipped;
    }

    @Test
    public void theEngineRejectsUnannotatedTriplesWhenItRunsSparqlPlans() {
        SmallDataset.Instance inst = new SmallDataset.Instance("running", "paper");
        Graph g = RDFDataMgr.loadGraph(inst.abox().toString());
        Triple annotation = g.find(Node.ANY, AnnotatedGraph.PROB, Node.ANY).next();
        g.delete(annotation);
        AnnotatedGraph abox = AnnotatedGraph.of(g, AnnotatedGraph.PROB);
        assertEquals(1, abox.unannotated().size());
        PlanSet plans = PlanSet.read(TestDatasetSafePlans.plans("running"));
        assertThrows(IllegalArgumentException.class,
                () -> new ProbMatEngine(plans, abox, SmallDataset.rules("running")));
    }

    @Test
    public void theConditioningScopeIsRecordedOnlyWhenBottomIsDerived() {
        for (SmallDataset.Instance inst : SmallDataset.instances()) {
            ProbMatEngine e = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans(inst.family())),
                    AnnotatedGraph.read(inst.abox().toString()), SmallDataset.rules(inst.family()));
            PlanSet plans = PlanSet.read(TestDatasetSafePlans.plans(inst.family()));
            boolean needed = inst.truth().botInMaterialization()
                    && !Set.copyOf(plans.recordedForPlans()).containsAll(plans.recorded());
            assertEquals(needed, e.fullScope(), inst.toString());
        }
        ProbMatEngine consistent = new ProbMatEngine(PlanSet.read(TestDatasetSafePlans.plans("conditioning")),
                AnnotatedGraph.read(new SmallDataset.Instance("conditioning", "consistent").abox().toString()),
                SmallDataset.rules("conditioning"));
        assertFalse(consistent.fullScope());
        assertEquals(0, consistent.recordedCounts()[0]);
        assertEquals(1.0, consistent.consistency(), 0.0);
    }
}
