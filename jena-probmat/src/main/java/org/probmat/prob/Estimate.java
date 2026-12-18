package org.probmat.prob;

/**
 * A probability or sound bounds on it: lower &le; Pr &le; upper. {@link Method#EXACT} and {@link Method#EXTERNAL}
 * carry lower = upper; {@link Method#BOUNDS} and {@link Method#APPROX} carry an interval. An APPROX interval is at
 * most 2 epsilon wide, so its midpoint is an absolute epsilon-approximation of Pr (Olteanu, Huang and Koch, ICDE
 * 2010, Proposition 5.8).
 */
public record Estimate(double lower, double upper, Method method) {

    /** The absolute error epsilon of an approximation, {@code -Dprobmat.epsilon} (default 0.01). */
    public static final double EPSILON = Double.parseDouble(System.getProperty("probmat.epsilon", "0.01"));

    /** How the value was obtained. */
    public enum Method {
        /** In the store: a plan, read-once evaluation, Shannon expansion, factoring or a small core. */
        EXACT,
        /** Exactly, by the external weighted model counter. */
        EXTERNAL,
        /** Sound bounds, because the computation exceeded its limits before the bounds came within 2 epsilon. */
        BOUNDS,
        /** Sound bounds at most 2 epsilon apart, whose midpoint is an epsilon-approximation. */
        APPROX
    }

    public Estimate {
        if (!Double.isFinite(lower) || !Double.isFinite(upper)
                || lower < 0.0 || upper > 1.0 || lower > upper) {
            throw new IllegalArgumentException("invalid probability interval [" + lower + ", " + upper + "]");
        }
        if (method == null || ((method == Method.EXACT || method == Method.EXTERNAL) && lower != upper)) {
            throw new IllegalArgumentException("a point estimate needs equal endpoints and a method");
        }
        if (method == Method.APPROX && upper - lower > 2.0 * EPSILON) {
            throw new IllegalArgumentException("an approximation needs bounds at most 2 epsilon apart");
        }
    }

    public static Estimate exact(double p) {
        return new Estimate(p, p, Method.EXACT);
    }

    public static Estimate external(double p) {
        return new Estimate(p, p, Method.EXTERNAL);
    }

    public static Estimate bounds(double lower, double upper) {
        return new Estimate(lower, upper, Method.BOUNDS);
    }

    /** APPROX when the bounds are at most 2 epsilon apart, otherwise BOUNDS. */
    public static Estimate approx(double lower, double upper) {
        return new Estimate(lower, upper, upper - lower <= 2.0 * EPSILON ? Method.APPROX : Method.BOUNDS);
    }

    /** Whether the estimate is the probability itself, computed in the store or by the external counter. */
    public boolean isExact() {
        return method == Method.EXACT || method == Method.EXTERNAL;
    }

    /** Whether the estimate gives a value: the exact probability or the midpoint of an approximation. */
    public boolean hasValue() {
        return method != Method.BOUNDS;
    }

    /** The exact probability, or the midpoint of the bounds, an epsilon-approximation when {@link #hasValue()}. */
    public double value() {
        return isExact() ? lower : lower + (upper - lower) / 2.0;
    }

    public double width() {
        return upper - lower;
    }

    /** The intersection of two sound intervals on the same probability, which is again sound. */
    public Estimate meet(Estimate o) {
        if (isExact()) {
            return this;
        }
        if (o.isExact()) {
            return o;
        }
        double lo = Math.max(lower, o.lower);
        double hi = Math.min(upper, o.upper);
        if (lo > hi) {
            throw new IllegalArgumentException("disjoint sound intervals " + this + " and " + o);
        }
        return approx(lo, hi);
    }

    /**
     * The estimate of the conjunction of two independent events: the bounds multiply, since both factors lie in
     * [0, 1]. Two exact factors give an exact product, by the counter when one of them is; with an approximation
     * the product is an approximation when its bounds are at most 2 epsilon apart; it is bounded as soon as one
     * factor is.
     */
    public Estimate times(Estimate o) {
        if (isExact() && o.isExact()) {
            Method m = method == Method.EXTERNAL || o.method == Method.EXTERNAL ? Method.EXTERNAL : Method.EXACT;
            return new Estimate(lower * o.lower, upper * o.upper, m);
        }
        double lo = product(lower, o.lower, false);
        double hi = product(upper, o.upper, true);
        return method == Method.BOUNDS || o.method == Method.BOUNDS ? bounds(lo, hi) : approx(lo, hi);
    }

    private static double product(double a, double b, boolean up) {
        if (a == 0.0 || b == 0.0) {
            return 0.0;
        }
        if (a == 1.0 || b == 1.0) {
            return a * b;
        }
        // A positive product can underflow to zero; its upper bound must stay positive.
        return up ? Probability.up(a * b) : Probability.down(a * b);
    }
}
