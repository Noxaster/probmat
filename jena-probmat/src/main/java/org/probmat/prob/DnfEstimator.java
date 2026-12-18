package org.probmat.prob;

import java.util.BitSet;
import java.util.List;
import java.util.OptionalDouble;

/**
 * The probability of a monotone DNF beyond the budget of {@link ExactDnf}: the external counter on the CNF of its
 * negation ({@link WeightedCnf#negatedDnf}), and when the counter is unavailable, out of budget or exceeds its limits,
 * an epsilon-approximation by the bounds of {@link DnfBounds#approximate}, starting from
 * {@code -Dprobmat.dnfBoundBudget} expansion steps (default 100,000) and returning sound bounds when
 * {@code -Dprobmat.dnfBoundBudgetMax} steps (default 1,600,000) do not bring them within 2 epsilon.
 */
public final class DnfEstimator {
    public static final long BOUND_BUDGET = Long.getLong("probmat.dnfBoundBudget", 100_000L);
    public static final long MAX_BOUND_BUDGET = Long.getLong("probmat.dnfBoundBudgetMax", 1_600_000L);

    private DnfEstimator() {}

    /** ExactDnf within its default budget, then {@link #beyondExact}. */
    public static Estimate estimate(List<BitSet> terms, double[] p) {
        try {
            return Estimate.exact(ExactDnf.probability(terms, p));
        } catch (NotComputed beyond) {
            return beyondExact(terms, p);
        }
    }

    /** The external counter, then the approximation; for a DNF that ExactDnf has already failed on. */
    public static Estimate beyondExact(List<BitSet> terms, double[] p) {
        for (BitSet t : terms) {
            boolean certain = true;
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                certain &= p[v] >= 1.0;
            }
            if (certain) {
                return Estimate.exact(1.0);
            }
        }
        if (ExternalCounter.withinBudget()) {
            WeightedCnf cnf = WeightedCnf.negatedDnf(terms, p);
            OptionalDouble c = cnf.clauses() == 0 ? OptionalDouble.of(1.0)
                    : ExternalCounter.count(cnf, false, ExternalCounter.callSeconds());
            if (c.isPresent() && c.getAsDouble() < 1.0 - ExternalCounter.CANCELLATION) {
                return Estimate.external(1.0 - c.getAsDouble());
            }
            // A complementary count rounded to 1 cannot distinguish a rare event from an impossible one.
        }
        return DnfBounds.approximate(terms, p, BOUND_BUDGET, Math.max(BOUND_BUDGET, MAX_BOUND_BUDGET));
    }
}
