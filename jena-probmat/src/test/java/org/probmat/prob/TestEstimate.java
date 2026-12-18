package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.math.BigDecimal;
import java.util.Random;

import org.junit.jupiter.api.Test;

public class TestEstimate {
    @Test
    public void rejectsInvalidIntervalsAndPointEstimates() {
        assertThrows(IllegalArgumentException.class, () -> Estimate.bounds(1e-20, 0));
        assertThrows(IllegalArgumentException.class, () -> Estimate.bounds(-0.1, 0.5));
        assertThrows(IllegalArgumentException.class, () -> Estimate.bounds(0.5, 1.1));
        for (double p : new double[] {Double.NaN, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, -0.1, 1.1}) {
            assertThrows(IllegalArgumentException.class, () -> Estimate.exact(p));
            assertThrows(IllegalArgumentException.class, () -> Estimate.external(p));
        }
        assertThrows(IllegalArgumentException.class, () -> new Estimate(0.1, 0.2, Estimate.Method.EXACT));
        assertThrows(IllegalArgumentException.class, () -> new Estimate(0, 1, null));
        assertThrows(IllegalArgumentException.class, () -> new Estimate(0.1, 0.2, Estimate.Method.APPROX));
    }

    private static void checkProduct(Estimate a, Estimate b) {
        Estimate result = a.times(b);
        BigDecimal lower = new BigDecimal(a.lower()).multiply(new BigDecimal(b.lower()));
        BigDecimal upper = new BigDecimal(a.upper()).multiply(new BigDecimal(b.upper()));
        assertTrue(new BigDecimal(result.lower()).compareTo(lower) <= 0, a + " * " + b + ": lower");
        assertTrue(new BigDecimal(result.upper()).compareTo(upper) >= 0, a + " * " + b + ": upper");
        assertEquals(Estimate.Method.BOUNDS, result.method());
    }

    @Test
    public void intervalProductsEncloseExactBinaryEndpointProducts() {
        checkProduct(Estimate.bounds(0.1, 0.2), Estimate.exact(0.1));
        checkProduct(Estimate.bounds(1e-200, 2e-200), Estimate.exact(1e-200));
        checkProduct(Estimate.bounds(Double.MIN_VALUE, Double.MIN_NORMAL), Estimate.external(0.5));
        Random random = new Random(20261003);
        for (int i = 0; i < 500; i++) {
            double a = Math.scalb(random.nextDouble(), -random.nextInt(1074));
            double b = Math.scalb(random.nextDouble(), -random.nextInt(1074));
            checkProduct(Estimate.bounds(Math.min(a, b), Math.max(a, b)), Estimate.exact(random.nextDouble()));
        }
    }

    @Test
    public void zeroAndOneDoNotWidenAnInterval() {
        Estimate interval = Estimate.bounds(0.1, 0.2);
        assertEquals(interval, interval.times(Estimate.exact(1)));
        assertEquals(Estimate.bounds(0, 0), interval.times(Estimate.exact(0)));
        assertEquals(Estimate.exact(0.25), Estimate.exact(0.5).times(Estimate.exact(0.5)));
        assertEquals(Estimate.external(0.25), Estimate.external(0.5).times(Estimate.exact(0.5)));
    }

    @Test
    public void approximationsAreNarrowIntervalsWithAMidpoint() {
        assertEquals(Estimate.Method.BOUNDS, Estimate.approx(0.1, 0.2).method());
        Estimate a = Estimate.approx(0.5, 0.5 + Estimate.EPSILON);
        assertEquals(Estimate.Method.APPROX, a.method());
        assertTrue(a.hasValue() && !a.isExact());
        assertEquals(0.5 + Estimate.EPSILON / 2, a.value(), 1e-15);
        assertEquals(Estimate.approx(0.3, 0.31), Estimate.bounds(0.2, 0.31).meet(Estimate.bounds(0.3, 0.5)));
        assertEquals(Estimate.exact(0.4), Estimate.bounds(0.2, 0.5).meet(Estimate.exact(0.4)));
        Estimate narrow = Estimate.approx(0.495, 0.505).times(Estimate.exact(0.5));
        assertEquals(Estimate.Method.APPROX, narrow.method());
        assertTrue(narrow.lower() <= 0.2475 && narrow.upper() >= 0.2525, narrow.toString());
        assertEquals(Estimate.Method.EXTERNAL, Estimate.external(0.5).times(Estimate.exact(0.5)).method());
    }
}
