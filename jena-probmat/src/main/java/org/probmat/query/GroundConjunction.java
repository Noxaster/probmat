package org.probmat.query;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.probmat.engine.ProbMatEngine;
import org.probmat.prob.NotComputed;

/** Evaluate an AND of fact DNFs without distributing it into a DNF of the whole group. */
final class GroundConjunction {
    private final ProbMatEngine engine;
    private final QueryLineage.Budget budget;

    GroundConjunction(ProbMatEngine engine, MaterializedQuery.Limits limits) {
        this.engine = engine;
        this.budget = new QueryLineage.Budget(limits);
    }

    double probability(Iterable<Triple> facts) {
        return probability(facts, Boolean.getBoolean("probmat.querySharedTables"));
    }

    double probability(Iterable<Triple> facts, boolean tables) {
        List<List<Set<Triple>>> factors = new ArrayList<>();
        for (Triple fact : facts) {
            budget.work();
            var d = engine.lineageDnf(fact);
            if (d.terms().size() > budget.limits.maxTerms()) throw new NotComputed("Query lineage exceeds its term limit");
            List<Set<Triple>> terms = new ArrayList<>();
            for (var term : QueryLineage.clauses(d)) {
                budget.work();
                var residual = new java.util.LinkedHashSet<Triple>();
                boolean impossible = false;
                for (Triple event : term) {
                    budget.work();
                    double p = engine.eventProbability(event);
                    if (p == 0) { impossible = true; break; }
                    if (p != 1) residual.add(event);
                }
                if (!impossible) terms.add(residual);
            }
            if (terms.isEmpty()) return 0;
            if (terms.stream().noneMatch(Set::isEmpty)) factors.add(terms);
        }
        return tables ? new SharedEventTables(engine, budget).probability(factors) : solve(factors, 0);
    }

    // Different components have disjoint primitive events. Inside each component condition on
    // a shared event, then recompute components. No independence assumption on answer tuples.
    private double solve(List<List<Set<Triple>>> factors, int depth) {
        budget.work();
        if (factors.isEmpty()) return 1;
        if (factors.size() == 1) return engine.probability(QueryLineage.dnf(factors.get(0)));
        Map<Triple, Integer> owner = new LinkedHashMap<>();
        Map<Triple, Integer> frequency = new LinkedHashMap<>();
        int[] parent = new int[factors.size()];
        for (int i = 0; i < factors.size(); i++) {
            parent[i] = i;
            Set<Triple> seen = new java.util.HashSet<>();
            for (var term : factors.get(i)) for (Triple t : term) {
                budget.work();
                if (!seen.add(t)) continue;
                Integer other = owner.putIfAbsent(t, i);
                if (other != null) {
                    parent[root(parent, other)] = root(parent, i);
                    frequency.merge(t, 1, Integer::sum);
                }
            }
        }
        Map<Integer, List<List<Set<Triple>>>> parts = new LinkedHashMap<>();
        for (int i = 0; i < factors.size(); i++) {
            parts.computeIfAbsent(root(parent, i), k -> new ArrayList<>()).add(factors.get(i));
        }
        if (parts.size() > 1) {
            double p = 1;
            for (var component : parts.values()) p *= solve(component, depth);
            return p;
        }
        if (depth >= 128) throw new NotComputed("Query lineage exceeds its conditioning depth");
        Triple shared = frequency.entrySet().stream().max(Map.Entry.comparingByValue()).orElseThrow().getKey();
        Set<Triple> alternatives = interchangeable(factors, frequency, shared);
        double p = 0;
        for (Triple event : alternatives) p += (1 - p) * engine.eventProbability(event);
        return p * branch(factors, alternatives, true, depth) + (1 - p) * branch(factors, alternatives, false, depth);
    }

    private record Use(int factor, Set<Triple> remainder) {}

    // Two primitive events are interchangeable only when removing each one gives exactly
    // the same set of (factor, residual conjunction) pairs. The formula then depends on
    // them only through their disjunction. Equal probabilities alone are insufficient.
    private Set<Triple> interchangeable(List<List<Set<Triple>>> factors, Map<Triple, Integer> frequency,
                                         Triple shared) {
        Map<Triple, Set<Use>> uses = new LinkedHashMap<>();
        for (int i = 0; i < factors.size(); i++) {
            for (var term : factors.get(i)) {
                if (term.size() > 32) return Set.of(shared);
                for (Triple t : term) {
                    budget.work();
                    if (!frequency.get(shared).equals(frequency.get(t))) continue;
                    var rest = new java.util.HashSet<>(term);
                    rest.remove(t);
                    uses.computeIfAbsent(t, k -> new java.util.HashSet<>()).add(new Use(i, rest));
                }
            }
        }
        var group = new java.util.LinkedHashSet<Triple>();
        uses.forEach((t, signature) -> { if (uses.get(shared).equals(signature)) group.add(t); });
        return group;
    }

    private double branch(List<List<Set<Triple>>> factors, Set<Triple> events, boolean value, int depth) {
        List<List<Set<Triple>>> next = new ArrayList<>();
        for (var factor : factors) {
            var residual = new java.util.LinkedHashSet<Set<Triple>>();
            boolean satisfied = false;
            for (var term : factor) {
                budget.work();
                if (java.util.Collections.disjoint(term, events)) residual.add(term);
                else if (value) {
                    if (term.size() == 1) { satisfied = true; break; }
                    var copy = new java.util.LinkedHashSet<>(term);
                    copy.removeAll(events);
                    residual.add(copy);
                }
            }
            if (satisfied) continue;
            if (residual.isEmpty()) return 0;
            next.add(new ArrayList<>(residual));
        }
        return solve(next, depth + 1);
    }

    private static int root(int[] parent, int v) {
        while (parent[v] != v) {
            parent[v] = parent[parent[v]];
            v = parent[v];
        }
        return v;
    }
}
