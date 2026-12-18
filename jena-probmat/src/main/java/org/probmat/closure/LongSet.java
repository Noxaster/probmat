package org.probmat.closure;

import java.util.Arrays;
import java.util.NoSuchElementException;
import java.util.PrimitiveIterator;

/**
 * A set of non-negative longs with open addressing and linear probing, for the codes {@code u << 32 | v} of the
 * pairs of a closure. It stores no boxed values, so a set of n codes takes at most 32 n bytes.
 */
final class LongSet {
    private static final long EMPTY = -1L;
    private long[] table = new long[16];
    private int size;

    LongSet() {
        Arrays.fill(table, EMPTY);
    }

    static long code(int u, int v) {
        return ((long) u << 32) | (v & 0xffffffffL);
    }

    static int first(long code) {
        return (int) (code >>> 32);
    }

    static int second(long code) {
        return (int) code;
    }

    int size() {
        return size;
    }

    boolean contains(long k) {
        int mask = table.length - 1;
        for (int i = mix(k) & mask; ; i = (i + 1) & mask) {
            long v = table[i];
            if (v == EMPTY) {
                return false;
            }
            if (v == k) {
                return true;
            }
        }
    }

    /** Adds k and returns whether it was absent. */
    boolean add(long k) {
        if (k < 0) {
            throw new IllegalArgumentException("negative code " + k);
        }
        if ((size + 1L) * 2 > table.length) {
            grow();
        }
        int mask = table.length - 1;
        for (int i = mix(k) & mask; ; i = (i + 1) & mask) {
            long v = table[i];
            if (v == EMPTY) {
                table[i] = k;
                size++;
                return true;
            }
            if (v == k) {
                return false;
            }
        }
    }

    private void grow() {
        long[] old = table;
        table = new long[old.length * 2];
        Arrays.fill(table, EMPTY);
        size = 0;
        for (long v : old) {
            if (v != EMPTY) {
                add(v);
            }
        }
    }

    private static int mix(long k) {
        long h = k * 0x9E3779B97F4A7C15L;
        return (int) (h ^ (h >>> 29));
    }

    PrimitiveIterator.OfLong iterator() {
        return new PrimitiveIterator.OfLong() {
            int i = advance(0);

            private int advance(int from) {
                while (from < table.length && table[from] == EMPTY) {
                    from++;
                }
                return from;
            }

            @Override
            public boolean hasNext() {
                return i < table.length;
            }

            @Override
            public long nextLong() {
                if (!hasNext()) {
                    throw new NoSuchElementException();
                }
                long v = table[i];
                i = advance(i + 1);
                return v;
            }
        };
    }
}
