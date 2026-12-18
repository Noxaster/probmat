package org.probmat.lineage;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * DNF terms as sorted int arrays of variable indices, and the operations of {@link LineageDnf} on them.
 * <p>
 * A term is a strictly increasing int array and is never modified after it is built, so terms are shared between
 * DNFs. {@link #minimize} returns the terms in exactly the order of {@link LineageDnf#minimize(List)} on the same
 * terms as bit sets: distinct terms in the order of their first occurrence, stably sorted by size, without the terms
 * that contain an earlier kept term. The scratch arrays are sized by the number of variables and reused, so an
 * instance serves one thread.
 */
final class SparseTerms {
    static final int[] EMPTY = new int[0];
    static final int[][] NONE = new int[0][];

    /** Per variable: the generation of the kept singleton term with that variable. */
    private int[] singleton = new int[0];
    /** Per variable: the generation of the bucket of kept larger terms whose first variable it is, and its head. */
    private int[] bucketGeneration = new int[0];
    private int[] bucketHead = new int[0];
    /** The kept larger terms, chained per bucket. */
    private int[][] chained = new int[16][];
    private int[] next = new int[16];
    private int generation;

    /** Makes room for the variables below n. */
    void ensureVariables(int n) {
        if (n > singleton.length) {
            int m = Math.max(n, 2 * singleton.length);
            singleton = Arrays.copyOf(singleton, m);
            bucketGeneration = Arrays.copyOf(bucketGeneration, m);
            bucketHead = Arrays.copyOf(bucketHead, m);
        }
    }

    /** The union of two terms; one of them when it contains the other. */
    static int[] union(int[] a, int[] b) {
        if (a.length == 0) {
            return b;
        }
        if (b.length == 0) {
            return a;
        }
        int[] out = new int[a.length + b.length];
        int i = 0;
        int j = 0;
        int k = 0;
        while (i < a.length && j < b.length) {
            int x = a[i];
            int y = b[j];
            if (x < y) {
                out[k++] = x;
                i++;
            } else if (y < x) {
                out[k++] = y;
                j++;
            } else {
                out[k++] = x;
                i++;
                j++;
            }
        }
        while (i < a.length) {
            out[k++] = a[i++];
        }
        while (j < b.length) {
            out[k++] = b[j++];
        }
        if (k == b.length) {
            return b;
        }
        if (k == a.length) {
            return a;
        }
        return k == out.length ? out : Arrays.copyOf(out, k);
    }

    /** Whether every variable of the shorter term k occurs in t. */
    static boolean subset(int[] k, int[] t) {
        if (k.length > t.length) {
            return false;
        }
        if (k.length == 0) {
            return true;
        }
        if (k[0] < t[0] || k[k.length - 1] > t[t.length - 1]) {
            return false;
        }
        int j = 0;
        for (int x : k) {
            while (j < t.length && t[j] < x) {
                j++;
            }
            if (j == t.length || t[j] != x) {
                return false;
            }
            j++;
        }
        return true;
    }

    /** The term of the given variables, sorted, without duplicates. */
    static int[] of(int[] variables, int n) {
        int[] t = Arrays.copyOf(variables, n);
        Arrays.sort(t);
        int k = 0;
        for (int i = 0; i < t.length; i++) {
            if (k == 0 || t[k - 1] != t[i]) {
                t[k++] = t[i];
            }
        }
        return k == t.length ? t : Arrays.copyOf(t, k);
    }

    /** Whether two minimal DNFs have the same terms, in any order. */
    static boolean sameTerms(int[][] a, int[][] b) {
        if (a.length != b.length) {
            return false;
        }
        if (a.length == 0) {
            return true;
        }
        TermTable table = new TermTable(b.length);
        for (int[] t : b) {
            table.add(t);
        }
        for (int[] t : a) {
            if (!table.contains(t)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Removes duplicate terms and the terms that contain another term, in the order of
     * {@link LineageDnf#minimize(List)}. The variables of the terms must be below the size given to
     * {@link #ensureVariables}.
     */
    int[][] minimize(List<int[]> terms) {
        org.probmat.prob.EvaluationDeadline.check();
        int n = terms.size();
        if (n == 0) {
            return NONE;
        }
        if (n == 1) {
            return new int[][] {terms.get(0)};
        }
        List<int[]> distinct;
        if (n <= 8) {
            distinct = new ArrayList<>(n);
            for (int[] t : terms) {
                boolean seen = false;
                for (int[] d : distinct) {
                    if (Arrays.equals(d, t)) {
                        seen = true;
                        break;
                    }
                }
                if (!seen) {
                    distinct.add(t);
                }
            }
        } else {
            TermTable table = new TermTable(n);
            distinct = new ArrayList<>(n);
            for (int[] t : terms) {
                if (table.add(t)) {
                    distinct.add(t);
                }
            }
        }
        distinct.sort((x, y) -> Integer.compare(x.length, y.length));
        if (distinct.get(0).length == 0) {
            return new int[][] {distinct.get(0)};
        }
        if (++generation == Integer.MAX_VALUE) {
            Arrays.fill(singleton, 0);
            Arrays.fill(bucketGeneration, 0);
            generation = 1;
        }
        int g = generation;
        int chainedSize = 0;
        List<int[]> keep = new ArrayList<>(distinct.size());
        for (int[] t : distinct) {
            boolean absorbed = false;
            for (int i = 0; i < t.length && !absorbed; i++) {
                int v = t[i];
                if (singleton[v] == g) {
                    absorbed = true;
                    break;
                }
                if (bucketGeneration[v] == g) {
                    for (int c = bucketHead[v]; c >= 0; c = next[c]) {
                        org.probmat.prob.EvaluationDeadline.check();
                        int[] k = chained[c];
                        if (k.length < t.length && subset(k, t)) {
                            absorbed = true;
                            break;
                        }
                    }
                }
            }
            if (absorbed) {
                continue;
            }
            keep.add(t);
            if (t.length == 1) {
                singleton[t[0]] = g;
            } else {
                if (chainedSize == chained.length) {
                    chained = Arrays.copyOf(chained, 2 * chainedSize);
                    next = Arrays.copyOf(next, 2 * chainedSize);
                }
                int v = t[0];
                chained[chainedSize] = t;
                next[chainedSize] = bucketGeneration[v] == g ? bucketHead[v] : -1;
                bucketGeneration[v] = g;
                bucketHead[v] = chainedSize;
                chainedSize++;
            }
        }
        Arrays.fill(chained, 0, chainedSize, null);
        return keep.toArray(NONE);
    }

    /** An open-addressing set of terms by content. */
    private static final class TermTable {
        private final int[][] slots;
        private final int mask;

        TermTable(int expected) {
            int cap = Integer.highestOneBit(Math.max(4, expected * 2 - 1)) << 1;
            slots = new int[cap][];
            mask = cap - 1;
        }

        private int slot(int[] t) {
            int h = Arrays.hashCode(t);
            h ^= h >>> 16;
            int i = h & mask;
            while (slots[i] != null && !Arrays.equals(slots[i], t)) {
                i = (i + 1) & mask;
            }
            return i;
        }

        /** Adds the term; false if an equal term is present. */
        boolean add(int[] t) {
            int i = slot(t);
            if (slots[i] != null) {
                return false;
            }
            slots[i] = t;
            return true;
        }

        boolean contains(int[] t) {
            return slots[slot(t)] != null;
        }
    }
}
