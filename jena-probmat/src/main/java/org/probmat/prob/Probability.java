package org.probmat.prob;

/** Stable operations on independent probabilities and outward-rounded bounds. */
public final class Probability {
    private Probability() {}

    public static double union(double a, double b) {
        return a + (1.0 - a) * b;
    }

    public static double down(double p) {
        return Math.max(0.0, Math.nextDown(p));
    }

    public static double up(double p) {
        return Math.min(1.0, Math.nextUp(p));
    }

    public static double unionLower(double a, double b) {
        return down(a + down(down(1.0 - a) * b));
    }

    public static double unionUpper(double a, double b) {
        return up(a + up(up(1.0 - a) * b));
    }
}
