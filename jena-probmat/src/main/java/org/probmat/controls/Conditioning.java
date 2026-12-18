package org.probmat.controls;

import java.util.OptionalDouble;

import org.apache.jena.graph.Triple;
import org.probmat.engine.ProbMatEngine;

/**
 * Whether the probability that ProbMat reports for a triple is conditioned on consistency. Switched off, the constraints
 * are ignored and the engine reports Pr(f) where it otherwise reports Pr(f | cons).
 */
public enum Conditioning {
    /** Pr(f | cons), undefined when Pr(cons) = 0. */
    ON,
    /** Pr(f), ignoring the constraints. */
    OFF;

    /** The switch -Dprobmat.conditioning=off; on unless set to off. */
    public static Conditioning fromSystemProperty() {
        return "off".equalsIgnoreCase(System.getProperty("probmat.conditioning")) ? OFF : ON;
    }

    /** The reported probability of f; empty when conditioning is on and Pr(cons) = 0. */
    public OptionalDouble probability(ProbMatEngine e, Triple f) {
        return this == OFF ? OptionalDouble.of(e.probability(f)) : e.conditionalProbability(f);
    }
}
