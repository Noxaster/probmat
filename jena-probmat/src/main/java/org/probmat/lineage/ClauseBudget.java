package org.probmat.lineage;

import java.util.Collection;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.probmat.prob.NotComputed;

/** Allocation and work limits for an expansion of set-valued lineage clauses. */
public final class ClauseBudget {
    private long work = Long.getLong("probmat.lineageMaxWork", 1_000_000L);
    private long bytes = Math.min(Long.getLong("probmat.lineageMaxBytes", 64L << 20),
            Runtime.getRuntime().maxMemory() / 8);

    public ClauseBudget() {
        if (work <= 0 || bytes <= 0) {
            throw new IllegalArgumentException("lineage expansion budgets must be positive");
        }
    }

    /** Reserves the product before allocating any candidate sets or minimization buffers. */
    public void product(Collection<Set<Triple>> left, Collection<Set<Triple>> right) {
        long count = (long) left.size() * right.size();
        long width = (long) width(left) + width(right);
        long perTerm = 192 + 64 * width;
        if (count > Integer.MAX_VALUE - 8L || count > work || count > bytes / perTerm) {
            throw new NotComputed("lineage product exceeds its intermediate work or allocation budget");
        }
        work -= count;
        bytes -= count * perTerm;
    }

    private static int width(Collection<Set<Triple>> clauses) {
        int max = 0;
        for (Set<Triple> clause : clauses) {
            max = Math.max(max, clause.size());
        }
        return max;
    }
}
