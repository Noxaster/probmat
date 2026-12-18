package org.probmat.lineage;

import java.util.Arrays;

/** A growable array of ints, used for the append-only derivation log. */
final class IntArray {
    /** The largest array length the JVM allocates reliably. */
    static final int MAX_CAPACITY = Integer.MAX_VALUE - 8;

    private int[] data;
    private int size;

    IntArray(int initialCapacity) {
        data = new int[Math.max(4, initialCapacity)];
    }

    void add(int value) {
        if (size == data.length) {
            if (size == MAX_CAPACITY) {
                throw new IllegalStateException("the int array is full at " + size + " elements");
            }
            long grown = (long) data.length + (data.length >> 1) + 1;
            data = Arrays.copyOf(data, (int) Math.min(grown, MAX_CAPACITY));
        }
        data[size++] = value;
    }

    int get(int index) {
        return data[index];
    }

    int size() {
        return size;
    }

    /** Release the unused capacity. */
    void trim() {
        if (data.length != size) {
            data = Arrays.copyOf(data, size);
        }
    }

    int capacity() {
        return data.length;
    }
}
