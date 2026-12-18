package org.probmat.query;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.probmat.prob.Dnf;
import org.probmat.prob.NotComputed;

/** Boolean query operations over shared primitive events. */
final class QueryLineage {
    static final List<Set<Triple>> TRUE = List.of(Set.of());
    static final List<Set<Triple>> FALSE = List.of();

    static final class Budget {
        final MaterializedQuery.Limits limits;
        private long remaining;

        Budget(MaterializedQuery.Limits limits) {
            this.limits = limits;
            remaining = limits.maxWork();
        }

        void work() {
            if (remaining-- <= 0) throw new NotComputed("Query lineage exceeds its work budget");
        }

        void rows(int size) {
            if (size > limits.maxRows()) throw new NotComputed("Query exceeds its binding limit");
        }
    }

    static List<Set<Triple>> clauses(Dnf dnf) {
        List<Set<Triple>> result = new ArrayList<>();
        for (BitSet term : dnf.terms()) {
            Set<Triple> clause = new LinkedHashSet<>();
            term.stream().forEach(i -> clause.add(dnf.variables().get(i)));
            result.add(Set.copyOf(clause));
        }
        return List.copyOf(result);
    }

    static Dnf dnf(Collection<Set<Triple>> clauses) {
        Map<Triple, Integer> ids = new LinkedHashMap<>();
        List<BitSet> terms = new ArrayList<>();
        for (Set<Triple> clause : clauses) {
            BitSet term = new BitSet();
            for (Triple event : clause) term.set(ids.computeIfAbsent(event, t -> ids.size()));
            terms.add(term);
        }
        return Dnf.of(new ArrayList<>(ids.keySet()), terms);
    }

    static List<Set<Triple>> and(List<Set<Triple>> a, List<Set<Triple>> b, Budget budget) {
        List<Set<Triple>> result = new ArrayList<>();
        for (Set<Triple> left : a) for (Set<Triple> right : b) {
            budget.work();
            Set<Triple> clause = new LinkedHashSet<>(left);
            clause.addAll(right);
            add(result, clause, budget);
        }
        return List.copyOf(result);
    }

    static List<Set<Triple>> or(List<Set<Triple>> a, List<Set<Triple>> b, Budget budget) {
        List<Set<Triple>> result = new ArrayList<>(a);
        for (Set<Triple> clause : b) add(result, clause, budget);
        return List.copyOf(result);
    }

    private static void add(List<Set<Triple>> result, Set<Triple> clause, Budget budget) {
        budget.work();
        for (Set<Triple> kept : result) {
            budget.work();
            if (clause.containsAll(kept)) return;
        }
        result.removeIf(kept -> kept.containsAll(clause));
        result.add(Set.copyOf(clause));
        if (result.size() > budget.limits.maxTerms()) throw new NotComputed("Query lineage exceeds its term limit");
    }
}
