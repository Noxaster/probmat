package org.probmat.prob;

/** A per-thread query deadline; expiration must not be cached as a semantic limit. */
public final class EvaluationDeadline implements AutoCloseable {
    private static final ThreadLocal<Long> CURRENT = new ThreadLocal<>();
    private final Long previous;

    public static final class Expired extends RuntimeException {
        private Expired() { super("Per-fact evaluation deadline exceeded", null, false, false); }
    }

    private EvaluationDeadline(double seconds) {
        if (!Double.isFinite(seconds) || seconds <= 0 || seconds > 86400)
            throw new IllegalArgumentException("Invalid evaluation deadline");
        previous = CURRENT.get();
        long deadline = System.nanoTime() + (long) (seconds * 1e9);
        CURRENT.set(previous == null ? deadline : Math.min(previous, deadline));
    }

    public static EvaluationDeadline after(double seconds) { return new EvaluationDeadline(seconds); }

    public static void check() {
        Long deadline = CURRENT.get();
        if (deadline != null && System.nanoTime() - deadline >= 0) throw new Expired();
    }

    @Override public void close() {
        if (previous == null) CURRENT.remove(); else CURRENT.set(previous);
    }
}
