package org.probmat.controls;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.probmat.engine.ProbMatEngine;
import org.probmat.lineage.LineageRecorder;
import org.probmat.plan.PlanSet;
import org.probmat.plan.PlanSet.Relation;
import org.probmat.prob.Dnf;
import org.probmat.prob.Probability;

/**
 * Extensional evaluation with noisy-or: the probability of a derivation is the
 * product of the probabilities of its body triples, and the derivations of a triple combine by noisy-or, as if they
 * were independent.
 * <p>
 * Two readings of "along the derivations" are provided.
 * <ul>
 * <li>{@link #overProofs}: every minimal proof of a triple, that is, every term of the minimal DNF of its lineage,
 * counts as one derivation, and its leaves multiply. The value is well defined on recursive rules, and on derivation
 * trees without shared intermediate triples it equals stepwise propagation; the running example gives 0.8964.</li>
 * <li>{@link #stepwise}: the probabilities propagate rule by rule as the least fixpoint of
 * v(f) = 1 - (1 - p(f)) * prod over the derivations d of f of (1 - prod over the body triples b of d of v(b)),
 * with p(f) the annotated probability of an asserted triple and 0 otherwise. Derivations whose body contains their
 * own head are left out. On a cycle of derivations, for example the two directions of a symmetric or inverse
 * property, the fixpoint drives the values towards 1.</li>
 * </ul>
 */
public final class NoisyOr {
    private NoisyOr() {}

    /** Noisy-or over the minimal proofs: 1 - prod over the terms of (1 - prod of the probabilities of the term). */
    public static double overProofs(Dnf lineage, ToDoubleFunction<Triple> p) {
        double any = 0.0;
        for (BitSet t : lineage.terms()) {
            double proof = 1.0;
            for (int v = t.nextSetBit(0); v >= 0; v = t.nextSetBit(v + 1)) {
                proof *= p.applyAsDouble(lineage.variables().get(v));
            }
            any = Probability.union(any, proof);
        }
        return any;
    }

    /** The derivation hypergraph of a materialization: facts by index, and the derivations of each fact. */
    public static final class Derivations {
        final List<Triple> facts = new ArrayList<>();
        final Map<Triple, Integer> index = new HashMap<>();
        final List<List<int[]>> of = new ArrayList<>();
        final List<Set<List<Integer>>> seen = new ArrayList<>();
        long recorded;
        long virtual;

        int id(Triple t) {
            Integer i = index.get(t);
            if (i == null) {
                i = facts.size();
                index.put(t, i);
                facts.add(t);
                of.add(new ArrayList<>());
                seen.add(new HashSet<>());
            }
            return i;
        }

        /**
         * Adds a derivation unless its body contains the head; a derivation is its set of body triples, so the same
         * body found by two rules, or by a rule firing and a virtual derivation, counts once.
         */
        void add(int head, int[] body) {
            List<Integer> key = new ArrayList<>();
            for (int b : body) {
                if (b == head) {
                    return;
                }
                if (!key.contains(b)) {
                    key.add(b);
                }
            }
            key.sort(null);
            if (seen.get(head).add(key)) {
                int[] distinct = new int[key.size()];
                for (int i = 0; i < distinct.length; i++) {
                    distinct[i] = key.get(i);
                }
                of.get(head).add(distinct);
            }
        }

        public int size() {
            return facts.size();
        }

        /** The number of derivations of a triple, or -1 if it is not a fact of the materialization. */
        public int derivationsOf(Triple t) {
            Integer i = index.get(t);
            return i == null ? -1 : of.get(i).size();
        }

        /** Recorded derivations, and the virtual ones of transitive and symmetric closure properties. */
        public long[] counts() {
            return new long[] {recorded, virtual};
        }
    }

    /**
     * The derivations of every triple of the materialization of an engine that records every relation
     * ({@link PlanSet#recordingAll()}). The recorded rule firings come from the derivation log. The closure module
     * computes the pairs of a transitive property outside RETE, so their derivations by transitivity, and by symmetry
     * for a symmetric property, are added as virtual derivations over the closure pairs. The closure filter of the
     * engine leaves out rule firings that the minimal DNFs absorb but stepwise propagation counts, so the construction
     * throws if it left out any; -Dprobmat.closureFilter=false switches the filter off.
     *
     * @param maxVirtual the largest number of virtual derivations; beyond it the construction throws
     */
    public static Derivations derivations(ProbMatEngine e, PlanSet plans, long maxVirtual) {
        if (e.skippedByClosure() > 0) {
            throw new IllegalStateException("the closure filter left out " + e.skippedByClosure()
                    + " rule firings; run with -Dprobmat.closureFilter=false");
        }
        Derivations d = new Derivations();
        Node bot = ProbMatEngine.bottomNode(plans);
        Set<Triple> m = e.materialization();
        for (Triple t : m) {
            if (!t.getPredicate().equals(bot)) {
                d.id(t);
            }
        }
        LineageRecorder rec = e.recorder();
        for (int id = 0; id < rec.dictionary().size(); id++) {
            Triple head = rec.dictionary().triple(id);
            Integer h = d.index.get(head);
            if (h == null) {
                continue;
            }
            for (int k = 0; k < rec.log().derivationCount(id); k++) {
                int pos = rec.log().derivation(id, k);
                int[] body = new int[rec.log().bodyLengthAt(pos)];
                boolean known = true;
                for (int i = 0; i < body.length; i++) {
                    Integer b = d.index.get(rec.dictionary().triple(rec.log().bodyAt(pos, i)));
                    if (b == null) {
                        known = false;
                        break;
                    }
                    body[i] = b;
                }
                if (known) {
                    d.add(h, body);
                    d.recorded++;
                }
            }
        }
        for (Relation r : plans.relations().values()) {
            if (!r.transitive()) {
                continue;
            }
            Map<Node, List<Triple>> out = new LinkedHashMap<>();
            List<Triple> pairs = new ArrayList<>();
            for (Triple t : m) {
                if (t.getPredicate().equals(r.node())) {
                    pairs.add(t);
                    out.computeIfAbsent(t.getSubject(), x -> new ArrayList<>()).add(t);
                }
            }
            Set<Triple> pairSet = new HashSet<>(pairs);
            for (Triple xy : pairs) {
                for (Triple yz : out.getOrDefault(xy.getObject(), List.of())) {
                    Triple xz = Triple.create(xy.getSubject(), r.node(), yz.getObject());
                    if (!pairSet.contains(xz)) {
                        throw new IllegalStateException("the closure of " + r.name() + " lacks " + xz);
                    }
                    if (++d.virtual > maxVirtual) {
                        throw new IllegalStateException("more than " + maxVirtual + " virtual derivations for "
                                + r.name());
                    }
                    d.add(d.index.get(xz), new int[] {d.index.get(xy), d.index.get(yz)});
                }
                if (r.symmetric()) {
                    Triple yx = Triple.create(xy.getObject(), r.node(), xy.getSubject());
                    if (pairSet.contains(yx)) {
                        d.virtual++;
                        d.add(d.index.get(xy), new int[] {d.index.get(yx)});
                    }
                }
            }
        }
        return d;
    }

    /** The values of the stepwise fixpoint, and how the iteration ended. */
    public record Stepwise(Map<Triple, Double> values, int rounds, boolean converged, double lastChange) {}

    /**
     * Stepwise propagation by Gauss-Seidel rounds from 0, which converge to the least fixpoint because the update is
     * monotone. The iteration stops when the largest change of a round is below eps, or after maxRounds rounds.
     */
    public static Stepwise stepwise(Derivations d, ToDoubleFunction<Triple> asserted, double eps, int maxRounds) {
        int n = d.size();
        double[] base = new double[n];
        for (int i = 0; i < n; i++) {
            base[i] = asserted.applyAsDouble(d.facts.get(i));
        }
        double[] v = new double[n];
        double change = Double.POSITIVE_INFINITY;
        int round = 0;
        while (change >= eps && round < maxRounds) {
            change = 0.0;
            for (int i = 0; i < n; i++) {
                double nv = base[i];
                for (int[] body : d.of.get(i)) {
                    double prod = 1.0;
                    for (int b : body) {
                        prod *= v[b];
                    }
                    nv = Probability.union(nv, prod);
                }
                change = Math.max(change, Math.abs(nv - v[i]));
                v[i] = nv;
            }
            round++;
        }
        Map<Triple, Double> values = new HashMap<>();
        for (int i = 0; i < n; i++) {
            values.put(d.facts.get(i), v[i]);
        }
        return new Stepwise(values, round, change < eps, change);
    }
}
