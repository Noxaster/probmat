package org.probmat.lineage;

/**
 * Append-only log of rule firings in a compact int encoding.
 * <p>
 * Each firing occupies the ints [head, rule, nBody, body_1, ..., body_nBody].
 * After {@link #freeze()}, a CSR index gives the firings of each head in O(1).
 */
public final class DerivationLog {
    private final IntArray log = new IntArray(1 << 10);
    private int firings;

    private boolean frozen;
    private int[] headStart;
    private int[] firingOffsets;

    /** Append one firing. */
    public void append(int head, int rule, int[] body, int bodyLength) {
        if (frozen) {
            throw new IllegalStateException("the log is frozen");
        }
        log.add(head);
        log.add(rule);
        log.add(bodyLength);
        for (int i = 0; i < bodyLength; i++) {
            log.add(body[i]);
        }
        firings++;
    }

    public int firingCount() {
        return firings;
    }

    /**
     * Build the head index. The log accepts no further firings afterwards.
     * @param headIds the number of triple ids in use, so every head id is below it
     */
    public void freeze(int headIds) {
        if (frozen) {
            return;
        }
        log.trim();
        int[] count = new int[headIds + 1];
        for (int pos = 0; pos < log.size(); pos += 3 + log.get(pos + 2)) {
            count[log.get(pos) + 1]++;
        }
        for (int i = 0; i < headIds; i++) {
            count[i + 1] += count[i];
        }
        headStart = count;
        firingOffsets = new int[firings];
        int[] next = java.util.Arrays.copyOf(count, headIds);
        for (int pos = 0; pos < log.size(); pos += 3 + log.get(pos + 2)) {
            firingOffsets[next[log.get(pos)]++] = pos;
        }
        frozen = true;
    }

    /** The number of recorded derivations of a head. */
    public int derivationCount(int head) {
        requireFrozen();
        if (head + 1 >= headStart.length) {
            return 0;
        }
        return headStart[head + 1] - headStart[head];
    }

    /** The log position of the k-th derivation of a head. */
    public int derivation(int head, int k) {
        requireFrozen();
        return firingOffsets[headStart[head] + k];
    }

    public int ruleAt(int position) {
        return log.get(position + 1);
    }

    public int bodyLengthAt(int position) {
        return log.get(position + 2);
    }

    public int bodyAt(int position, int i) {
        return log.get(position + 3 + i);
    }

    /** Bytes of the log and of the head index, without the triple dictionary. */
    public long bytesUsed() {
        long ints = log.capacity();
        if (frozen) {
            ints += headStart.length + firingOffsets.length;
        }
        return 4L * ints;
    }

    private void requireFrozen() {
        if (!frozen) {
            throw new IllegalStateException("call freeze() first");
        }
    }
}
