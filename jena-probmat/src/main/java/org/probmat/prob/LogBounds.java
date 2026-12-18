package org.probmat.prob;

/** Outward-rounded natural logarithms of probabilities. */
public record LogBounds(double lower, double upper) {
    public static final LogBounds ZERO = new LogBounds(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY);
    public static final LogBounds ONE = new LogBounds(0.0, 0.0);

    public static LogBounds probability(double p) {
        return interval(p, p);
    }

    public static LogBounds interval(double lower, double upper) {
        return new LogBounds(logLower(lower), logUpper(upper));
    }

    public LogBounds multiply(LogBounds other) {
        if (equals(ZERO) || other.equals(ZERO)) return ZERO;
        if (equals(ONE)) return other;
        if (other.equals(ONE)) return this;
        return new LogBounds(Math.nextDown(lower + other.lower),
                Math.min(0.0, Math.nextUp(upper + other.upper)));
    }

    /** Addition for disjoint events, whose combined probability is at most one. */
    public LogBounds add(LogBounds other) {
        return new LogBounds(sum(lower, other.lower, false), sum(upper, other.upper, true));
    }

    public LogBounds complement() {
        return new LogBounds(complement(upper, false), complement(lower, true));
    }

    public Estimate probabilityBounds() {
        return Estimate.bounds(expLower(lower), expUpper(upper));
    }

    /** Numerator is a subevent of the denominator. */
    public Estimate divide(LogBounds denominator) {
        double lo = lower == Double.NEGATIVE_INFINITY ? 0.0
                : expLower(Math.nextDown(lower - denominator.upper));
        double hi = upper == Double.NEGATIVE_INFINITY ? 0.0
                : denominator.lower == Double.NEGATIVE_INFINITY ? 1.0
                : expUpper(Math.nextUp(upper - denominator.lower));
        return Estimate.bounds(lo, hi);
    }

    public double[] log10() {
        double log10Lower = down(Math.log(10.0));
        double log10Upper = up(Math.log(10.0));
        return new double[] {Math.nextDown(lower / log10Lower),
                Math.min(0.0, Math.nextUp(upper / log10Upper))};
    }

    private static double sum(double a, double b, boolean upper) {
        if (a == Double.NEGATIVE_INFINITY) return b;
        if (b == Double.NEGATIVE_INFINITY) return a;
        double m = Math.max(a, b);
        double delta = upper ? Math.nextUp(Math.min(a, b) - m) : Math.nextDown(Math.min(a, b) - m);
        double exp = upper ? up(Math.exp(delta)) : Math.max(0.0, down(Math.exp(delta)));
        double log = upper ? up(Math.log1p(exp)) : down(Math.log1p(exp));
        return Math.min(0.0, upper ? Math.nextUp(m + log) : Math.nextDown(m + log));
    }

    private static double complement(double x, boolean upper) {
        if (x == Double.NEGATIVE_INFINITY) return 0.0;
        if (x == 0.0) return Double.NEGATIVE_INFINITY;
        double q = -Math.expm1(x);
        return upper ? logUpper(Math.min(1.0, up(q))) : logLower(Math.max(0.0, down(q)));
    }

    private static double logLower(double p) {
        return p == 0.0 ? Double.NEGATIVE_INFINITY : p == 1.0 ? 0.0 : down(Math.log(p));
    }

    private static double logUpper(double p) {
        return p == 0.0 ? Double.NEGATIVE_INFINITY : p == 1.0 ? 0.0 : Math.min(0.0, up(Math.log(p)));
    }

    private static double expLower(double log) {
        return log == Double.NEGATIVE_INFINITY ? 0.0 : Math.max(0.0, Math.min(1.0, down(Math.exp(log))));
    }

    private static double expUpper(double log) {
        return log == Double.NEGATIVE_INFINITY ? 0.0 : Math.min(1.0, up(Math.exp(log)));
    }

    // Math's transcendental functions allow one ulp of error, unlike basic arithmetic.
    private static double down(double x) { return Math.nextDown(Math.nextDown(x)); }
    private static double up(double x) { return Math.nextUp(Math.nextUp(x)); }
}
