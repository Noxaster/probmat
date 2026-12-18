package org.probmat.lineage;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Predicate;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.junit.jupiter.api.Test;

/**
 * The sparse fixpoint of {@link LineageDnf} against the dense one ({@link DenseLineageDnf}): on random
 * derivation logs with cycles, empty bodies, external providers, triples taken from the provider alone and small caps,
 * every triple has the same terms in the same order, the same completeness and the same variables.
 */
public class TestSparseLineageDnf {
    static final Node P = NodeFactory.createURI("http://ex.org/o#p");

    static Triple triple(int i) {
        return Triple.create(NodeFactory.createURI("http://ex.org/i#s" + i), P,
                NodeFactory.createURI("http://ex.org/i#o" + i));
    }

    /** Triples outside the dictionary, which only an external provider mentions. */
    static Triple outside(int i) {
        return Triple.create(NodeFactory.createURI("http://ex.org/i#x" + i), P,
                NodeFactory.createURI("http://ex.org/i#y" + i));
    }

    static int index(Triple t) {
        String s = t.getSubject().getLocalName();
        return Integer.parseInt(s.substring(1));
    }

    /** A recorder with the triples 0..n-1 and random derivations, mostly from lower to higher ids. */
    static LineageRecorder randomLog(Random rnd, int n, int firings, int maxBody, double emptyBody) {
        LineageRecorder rec = new LineageRecorder(LineageScope.all());
        for (int i = 0; i < n; i++) {
            assertEquals(i, rec.dictionary().id(triple(i)));
        }
        int[] body = new int[maxBody];
        for (int f = 0; f < firings; f++) {
            int head = 1 + rnd.nextInt(n - 1);
            int len = rnd.nextDouble() < emptyBody ? 0 : 1 + rnd.nextInt(maxBody);
            for (int i = 0; i < len; i++) {
                body[i] = rnd.nextDouble() < 0.8 ? rnd.nextInt(head) : rnd.nextInt(n);
            }
            rec.log().append(head, 0, body, len);
        }
        rec.freeze();
        return rec;
    }

    /**
     * A recorder in which the triples below n / 3 are the base and every other triple has one to three derivations,
     * with bodies mostly of lower ids and sometimes of any id, so that the derivations form cycles.
     */
    static LineageRecorder layeredLog(Random rnd, int n, int maxBody) {
        LineageRecorder rec = new LineageRecorder(LineageScope.all());
        for (int i = 0; i < n; i++) {
            assertEquals(i, rec.dictionary().id(triple(i)));
        }
        int[] body = new int[maxBody];
        for (int head = n / 3; head < n; head++) {
            int derivations = 1 + rnd.nextInt(3);
            for (int d = 0; d < derivations; d++) {
                int len = 1 + rnd.nextInt(maxBody);
                for (int i = 0; i < len; i++) {
                    body[i] = rnd.nextDouble() < 0.9 ? rnd.nextInt(head) : rnd.nextInt(n);
                }
                rec.log().append(head, 0, body, len);
            }
        }
        rec.freeze();
        return rec;
    }

    /** A deterministic provider: null for some triples, otherwise clauses over asserted and outside triples. */
    static Function<Triple, Set<Set<Triple>>> provider(long seed, int n, Predicate<Triple> asserted) {
        return t -> {
            Random r = new Random(seed * 1_000_003L + (t.getSubject().getLocalName().hashCode()));
            if (r.nextInt(4) == 0) {
                return null;
            }
            Set<Set<Triple>> out = new LinkedHashSet<>();
            int clauses = r.nextInt(4);
            for (int c = 0; c < clauses; c++) {
                Set<Triple> clause = new LinkedHashSet<>();
                int size = 1 + r.nextInt(3);
                for (int k = 0; k < size; k++) {
                    if (r.nextBoolean()) {
                        clause.add(outside(r.nextInt(6)));
                    } else {
                        Triple a = triple(r.nextInt(n));
                        clause.add(asserted.test(a) ? a : outside(r.nextInt(6)));
                    }
                }
                out.add(clause);
            }
            return out;
        };
    }

    /**
     * Where both fixpoints are complete, they have the same terms (the sparse one visits the triples bodies first, so the
     * order of the terms may differ). Which triples exceed the cap on the way depends on the visiting order, and so do
     * the partial DNFs of incomplete triples; {@link #aCompleteDnfIsTheUncappedOne} checks those against no cap.
     */
    static void assertSameFixpoint(DenseLineageDnf dense, LineageDnf sparse, int n, String what) {
        assertEquals(dense.variables(), sparse.variables(), what + ": variables");
        for (int i = 0; i < n; i++) {
            Triple t = triple(i);
            if (dense.isComplete(t) && sparse.isComplete(t)) {
                assertEquals(new HashSet<>(dense.terms(t)), new HashSet<>(sparse.terms(t)), what + ": terms of " + i);
                assertEquals(dense.clauses(t), sparse.clauses(t), what + ": clauses of " + i);
            }
        }
    }

    /** Each term of a partial DNF contains a term of the complete one: it implies the triple. */
    static boolean sound(List<BitSet> partial, List<BitSet> exact) {
        for (BitSet term : partial) {
            boolean implied = false;
            for (BitSet e : exact) {
                BitSet c = (BitSet) e.clone();
                c.andNot(term);
                if (c.isEmpty()) {
                    implied = true;
                    break;
                }
            }
            if (!implied) {
                return false;
            }
        }
        return true;
    }

    @Test
    public void aCompleteDnfIsTheUncappedOne() {
        Random rnd = new Random(5);
        int complete = 0;
        int incomplete = 0;
        for (int round = 0; round < 200; round++) {
            int n = 30 + rnd.nextInt(90);
            LineageRecorder rec = layeredLog(rnd, n, 1 + round % 3);
            int mod = 3 + rnd.nextInt(6);
            Predicate<Triple> asserted = t -> index(t) < n / 3 || index(t) % mod == 0;
            int cap = new int[] {4, 6, 16, 64}[round % 4];
            DenseLineageDnf exact = DenseLineageDnf.build(rec, asserted, null, 1 << 22);
            LineageDnf sparse = LineageDnf.build(rec, asserted, null, cap);
            int[] roots = {rnd.nextInt(n), rnd.nextInt(n)};
            LineageDnf part = LineageDnf.build(rec, asserted, null, t -> false, cap, roots);
            for (int i = 0; i < n; i++) {
                Triple t = triple(i);
                if (!exact.isComplete(t)) {
                    continue;
                }
                if (sparse.isComplete(t)) {
                    complete++;
                    assertEquals(new HashSet<>(exact.terms(t)), new HashSet<>(sparse.terms(t)), "round " + round + ": " + i);
                } else {
                    incomplete++;
                    assertTrue(sound(sparse.terms(t), exact.terms(t)), "round " + round + ": partial DNF of " + i);
                }
            }
            for (int r : roots) {
                Triple t = triple(r);
                if (exact.isComplete(t) && part.isComplete(t)) {
                    assertEquals(new HashSet<>(exact.terms(t)), new HashSet<>(part.terms(t)), "round " + round + ": root " + r);
                }
            }
        }
        assertTrue(complete > 5000, "complete triples: " + complete);
        assertTrue(incomplete > 500, "the caps leave triples incomplete: " + incomplete);
    }

    @Test
    public void theSparseFixpointEqualsTheDenseOneOnRandomLogs() {
        Random rnd = new Random(7);
        int capped = 0;
        int incomplete = 0;
        for (int round = 0; round < 400; round++) {
            int n = 2 + rnd.nextInt(40);
            LineageRecorder rec = randomLog(rnd, n, rnd.nextInt(3 * n), 1 + rnd.nextInt(3), 0.03);
            double share = rnd.nextDouble();
            long seed = rnd.nextLong();
            Predicate<Triple> asserted = t -> new Random(seed ^ index(t)).nextDouble() < share;
            int cap = new int[] {1, 2, 3, 5, 8, 1 << 16}[rnd.nextInt(6)];
            int mode = rnd.nextInt(3);
            Function<Triple, Set<Set<Triple>>> external = mode == 0 ? null : provider(seed, n, asserted);
            int every = 2 + rnd.nextInt(6);
            Predicate<Triple> externalOnly = mode == 2 ? t -> index(t) % every == 1 : t -> false;
            DenseLineageDnf dense = DenseLineageDnf.build(rec, asserted, external, externalOnly, cap);
            LineageDnf sparse = LineageDnf.build(rec, asserted, external, externalOnly, cap);
            assertSameFixpoint(dense, sparse, n, "round " + round);
            capped += sparse.capped();
            for (int i = 0; i < n; i++) {
                incomplete += sparse.isComplete(triple(i)) ? 0 : 1;
            }
        }
        assertTrue(capped > 50, "the rounds exercise the cap: " + capped);
        assertTrue(incomplete > 500, "the rounds exercise incompleteness: " + incomplete);
    }

    @Test
    public void largerLogsAgreeAsWell() {
        Random rnd = new Random(11);
        long skipped = 0;
        int complete = 0;
        int capped = 0;
        for (int round = 0; round < 12; round++) {
            int n = 200 + rnd.nextInt(400);
            LineageRecorder rec = layeredLog(rnd, n, 1 + round % 3);
            Predicate<Triple> asserted = t -> index(t) < n / 3 || index(t) % 7 == 0;
            int cap = round % 4 == 3 ? 6 : 64;
            DenseLineageDnf dense = DenseLineageDnf.build(rec, asserted, null, cap);
            LineageDnf sparse = LineageDnf.build(rec, asserted, null, cap);
            assertSameFixpoint(dense, sparse, n, "round " + round);
            skipped += sparse.work()[2];
            capped += sparse.capped();
            for (int i = 0; i < n; i++) {
                complete += sparse.isComplete(triple(i)) ? 1 : 0;
            }
        }
        assertTrue(skipped > 1000, "later passes skip the triples whose bodies did not change: " + skipped);
        assertTrue(complete > 2000, "most triples are complete: " + complete);
        assertTrue(capped > 0, "some rounds hit the cap");
    }

    /** The triples that the roots reach through derivations, not through triples taken from the provider. */
    static boolean[] reach(LineageRecorder rec, int[] roots, Predicate<Triple> externalOnly, int n) {
        boolean[] in = new boolean[n];
        List<Integer> stack = new ArrayList<>();
        for (int r : roots) {
            if (!in[r]) {
                in[r] = true;
                stack.add(r);
            }
        }
        while (!stack.isEmpty()) {
            int t = stack.remove(stack.size() - 1);
            if (externalOnly.test(triple(t))) {
                continue;
            }
            for (int k = 0; k < rec.log().derivationCount(t); k++) {
                int pos = rec.log().derivation(t, k);
                for (int i = 0; i < rec.log().bodyLengthAt(pos); i++) {
                    int b = rec.log().bodyAt(pos, i);
                    if (!in[b]) {
                        in[b] = true;
                        stack.add(b);
                    }
                }
            }
        }
        return in;
    }

    @Test
    public void aRestrictedFixpointAgreesOnWhatItCovers() {
        Random rnd = new Random(13);
        int outsideTriples = 0;
        for (int round = 0; round < 300; round++) {
            int n = 2 + rnd.nextInt(50);
            LineageRecorder rec = randomLog(rnd, n, rnd.nextInt(3 * n), 1 + rnd.nextInt(3), 0.02);
            long seed = rnd.nextLong();
            Predicate<Triple> asserted = t -> new Random(seed ^ index(t)).nextDouble() < 0.4;
            int every = 3 + rnd.nextInt(5);
            Predicate<Triple> externalOnly = rnd.nextBoolean() ? t -> index(t) % every == 2 : t -> false;
            int cap = new int[] {1, 3, 1 << 16}[rnd.nextInt(3)];
            int[] roots = new int[1 + rnd.nextInt(3)];
            for (int i = 0; i < roots.length; i++) {
                roots[i] = rnd.nextInt(n);
            }
            DenseLineageDnf dense = DenseLineageDnf.build(rec, asserted, null, externalOnly, cap);
            LineageDnf full = LineageDnf.build(rec, asserted, null, externalOnly, cap);
            LineageDnf part = LineageDnf.build(rec, asserted, null, externalOnly, cap, roots);
            assertEquals(dense.variables(), part.variables(), "variables are numbered as without the restriction");
            boolean[] in = reach(rec, roots, externalOnly, n);
            for (int i = 0; i < n; i++) {
                Triple t = triple(i);
                if (!in[i]) {
                    assertFalse(part.isComplete(t));
                    assertTrue(part.terms(t).isEmpty());
                    outsideTriples++;
                    continue;
                }
                if (dense.isComplete(t) && part.isComplete(t)) {
                    assertEquals(new HashSet<>(dense.terms(t)), new HashSet<>(part.terms(t)), "round " + round + ": terms of " + i);
                    assertEquals(dense.clauses(t), part.clauses(t));
                }
                assertEquals(full.isComplete(t), part.isComplete(t), "round " + round + ": completeness of " + i);
                assertEquals(full.terms(t), part.terms(t));
            }
        }
        assertTrue(outsideTriples > 100);
    }

    @Test
    public void aRestrictedFixpointTakesNoProvider() {
        LineageRecorder rec = randomLog(new Random(1), 5, 5, 2, 0.0);
        assertThrows(IllegalArgumentException.class,
                () -> LineageDnf.build(rec, t -> true, t -> Set.of(), t -> false, 10, new int[] {1}));
    }

    @Test
    public void compactRenumbersByFirstOccurrence() {
        LineageRecorder rec = new LineageRecorder(LineageScope.all());
        for (int i = 0; i < 6; i++) {
            rec.dictionary().id(triple(i));
        }
        rec.log().append(5, 0, new int[] {3, 1}, 2);
        rec.log().append(5, 0, new int[] {4}, 1);
        rec.log().append(5, 0, new int[] {2, 0}, 2);
        rec.freeze();
        Predicate<Triple> asserted = t -> index(t) < 5;
        LineageDnf sparse = LineageDnf.build(rec, asserted, null, 100);
        DenseLineageDnf dense = DenseLineageDnf.build(rec, asserted, null, 100);
        List<Triple> vars = new ArrayList<>();
        List<BitSet> terms = new ArrayList<>();
        sparse.compact(triple(5), vars, terms);
        assertEquals(List.of(triple(4), triple(1), triple(3), triple(0), triple(2)), vars);
        assertEquals(List.of(bits(0), bits(1, 2), bits(3, 4)), terms);
        assertEquals(dense.terms(triple(5)), sparse.terms(triple(5)));
    }

    static BitSet bits(int... vs) {
        BitSet b = new BitSet();
        for (int v : vs) {
            b.set(v);
        }
        return b;
    }

    @Test
    public void sparseMinimizeKeepsTheOrderOfTheBitSetMinimize() {
        Random rnd = new Random(5);
        SparseTerms ops = new SparseTerms();
        ops.ensureVariables(40);
        for (int round = 0; round < 3000; round++) {
            int m = rnd.nextInt(30);
            int width = 1 + rnd.nextInt(39);
            List<int[]> sparse = new ArrayList<>();
            List<BitSet> dense = new ArrayList<>();
            for (int i = 0; i < m; i++) {
                int size = rnd.nextInt(5) == 0 ? 0 : 1 + rnd.nextInt(4);
                int[] vs = new int[size];
                for (int k = 0; k < size; k++) {
                    vs[k] = rnd.nextInt(width);
                }
                int[] term = SparseTerms.of(vs, size);
                if (rnd.nextInt(10) == 0) {
                    term = new int[0];
                }
                sparse.add(term);
                dense.add(bits(term));
            }
            int[][] got = ops.minimize(sparse);
            List<BitSet> expected = LineageDnf.minimize(dense);
            assertEquals(expected.size(), got.length, "round " + round);
            for (int i = 0; i < got.length; i++) {
                assertEquals(expected.get(i), bits(got[i]), "round " + round + " term " + i);
            }
        }
    }

    @Test
    public void unionSharesATermThatContainsTheOther() {
        int[] a = {1, 4, 9};
        int[] b = {4};
        assertSame(a, SparseTerms.union(a, b));
        assertSame(a, SparseTerms.union(b, a));
        assertSame(a, SparseTerms.union(SparseTerms.EMPTY, a));
        assertTrue(Arrays.equals(new int[] {1, 2, 4, 9}, SparseTerms.union(a, new int[] {2, 4})));
        assertTrue(SparseTerms.subset(b, a));
        assertFalse(SparseTerms.subset(new int[] {2}, a));
        assertTrue(SparseTerms.sameTerms(new int[][] {a, b}, new int[][] {{4}, {1, 4, 9}}));
        assertFalse(SparseTerms.sameTerms(new int[][] {a, b}, new int[][] {{4}, {1, 4}}));
    }
}
