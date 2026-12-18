package org.probmat.query;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Triple;
import org.probmat.engine.ProbMatEngine;
import org.probmat.prob.NotComputed;

/** Query-local variable elimination. Each factor is a fact DNF. Private primitive events
 * are integrated out inside their own factor. Only shared events index the remaining tables. */
final class SharedEventTables {
    private static final int MAX_WIDTH = 16;
    private final ProbMatEngine engine;
    private final QueryLineage.Budget budget;
    private final Map<Triple, Integer> index = new HashMap<>();
    private final List<Double> weights = new ArrayList<>();

    private record Use(int factor, Set<Triple> rest) {}
    private record Term(int mask, Set<Triple> local) {}
    private record Table(List<Integer> scope, double[] cells) {}

    SharedEventTables(ProbMatEngine engine, QueryLineage.Budget budget) {
        this.engine = engine;
        this.budget = budget;
    }

    double probability(List<List<Set<Triple>>> factors) {
        return probability(factors, Boolean.getBoolean("probmat.queryProjectedTables"));
    }

    double probability(List<List<Set<Triple>>> factors, boolean projectedTables) {
        indexShared(factors);
        List<Table> tables = new ArrayList<>();
        for (var factor : factors) tables.add(conditional(factor));
        while (true) {
            // Eliminate the event whose current neighbors form the smallest table.
            Map<Integer, Set<Integer>> neighbors = new LinkedHashMap<>();
            for (Table t : tables) {
                for (int v : t.scope()) {
                    budget.work();
                    neighbors.computeIfAbsent(v, k -> new LinkedHashSet<>()).addAll(t.scope());
                }
            }
            if (neighbors.isEmpty()) break;
            int pick = neighbors.entrySet().stream()
                    .min(java.util.Comparator.comparingInt(e -> e.getValue().size())).orElseThrow().getKey();
            var scope = new ArrayList<>(neighbors.get(pick));
            scope.remove(Integer.valueOf(pick));
            scope.add(0, pick);
            checkWidth(scope.size());
            List<Table> involved = new ArrayList<>();
            for (Table t : tables) if (t.scope().contains(pick)) involved.add(t);
            tables.removeAll(involved);
            double[] result = new double[1 << (scope.size() - 1)];
            double p = weights.get(pick);
            if (projectedTables && scope.size() > 2) {
                sumProjected(scope, involved, p, result);
                tables.add(new Table(List.copyOf(scope.subList(1, scope.size())), result));
                continue;
            }
            for (int state = 0; state < result.length * 2; state++) {
                double value = (state & 1) == 1 ? p : 1 - p;
                for (Table t : involved) {
                    budget.work();
                    int projected = 0;
                    for (int v : t.scope()) {
                        budget.work();
                        if ((state & (1 << scope.indexOf(v))) != 0) projected |= 1 << t.scope().indexOf(v);
                    }
                    value *= t.cells()[projected];
                }
                result[state >> 1] += value;
            }
            tables.add(new Table(List.copyOf(scope.subList(1, scope.size())), result));
        }
        double joint = 1;
        for (Table table : tables) joint *= table.cells()[0];
        return joint;
    }

    // The local assignment depends only on the two ordered scopes. Reuse it for
    // tables with the same scope in this bucket. The reuse keeps the product and
    // summation order. The query budget also pays for building the maps.
    private void sumProjected(List<Integer> scope, List<Table> involved, double p, double[] result) {
        Map<List<Integer>, int[]> cache = new HashMap<>();
        int[][] projections = new int[involved.size()][];
        for (int i = 0; i < involved.size(); i++) {
            budget.work();
            var local = involved.get(i).scope();
            projections[i] = cache.computeIfAbsent(local, key -> projection(scope, key, budget));
        }
        for (int state = 0; state < 2 * result.length; state++) {
            double value = (state & 1) == 1 ? p : 1 - p;
            for (int i = 0; i < involved.size(); i++) {
                budget.work();
                value *= involved.get(i).cells()[projections[i][state]];
            }
            result[state >> 1] += value;
        }
    }

    static int[] projection(List<Integer> scope, List<Integer> local, QueryLineage.Budget budget) {
        checkWidth(scope.size());
        int[] bits = new int[scope.size()];
        for (int i = 0; i < local.size(); i++) {
            budget.work();
            bits[scope.indexOf(local.get(i))] = 1 << i;
        }
        int[] cells = new int[1 << scope.size()];
        // Clear the lowest set bit to obtain an already computed assignment.
        for (int state = 1; state < cells.length; state++) {
            budget.work();
            cells[state] = cells[state & (state - 1)] | bits[Integer.numberOfTrailingZeros(state)];
        }
        return cells;
    }

    // Only collapse alternatives with identical residual clauses at every occurrence.
    // Equal incidence alone does not imply interchangeability.
    private void indexShared(List<List<Set<Triple>>> factors) {
        Map<Triple, Integer> owner = new LinkedHashMap<>();
        Map<Triple, Set<Use>> shared = new LinkedHashMap<>();
        for (int i = 0; i < factors.size(); i++) {
            for (var term : factors.get(i)) for (Triple event : term) {
                budget.work();
                Integer old = owner.putIfAbsent(event, i);
                if (old != null && old != i) shared.computeIfAbsent(event, t -> new HashSet<>());
            }
        }
        for (int i = 0; i < factors.size(); i++) {
            for (var term : factors.get(i)) for (Triple event : term) {
                budget.work();
                var uses = shared.get(event);
                if (uses != null) {
                    var rest = new HashSet<Triple>();
                    for (Triple other : term) {
                        budget.work();
                        if (!event.equals(other)) rest.add(other);
                    }
                    uses.add(new Use(i, rest));
                }
            }
        }
        Map<Set<Use>, Integer> groups = new HashMap<>();
        for (var entry : shared.entrySet()) {
            int id = groups.computeIfAbsent(entry.getValue(), k -> groups.size());
            if (id == weights.size()) weights.add(0.0);
            index.put(entry.getKey(), id);
            double p = weights.get(id);
            weights.set(id, p + (1 - p) * engine.eventProbability(entry.getKey()));
        }
    }

    private Table conditional(List<Set<Triple>> factor) {
        List<Integer> scope = new ArrayList<>();
        Set<Term> terms = new LinkedHashSet<>();
        for (Set<Triple> term : factor) {
            int mask = 0;
            Set<Triple> local = new LinkedHashSet<>();
            for (Triple event : term) {
                budget.work();
                Integer id = index.get(event);
                if (id == null) local.add(event);
                else {
                    if (!scope.contains(id)) scope.add(id);
                    checkWidth(scope.size());
                    mask |= 1 << scope.indexOf(id);
                }
            }
            terms.add(new Term(mask, local));
        }
        double[] cells = new double[1 << scope.size()];
        for (int state = 0; state < cells.length; state++) {
            budget.work();
            Set<Set<Triple>> dnf = new LinkedHashSet<>();
            for (Term term : terms) {
                budget.work();
                if ((state & term.mask()) == term.mask()) dnf.add(term.local());
            }
            cells[state] = dnf.isEmpty() ? 0 : dnf.contains(Set.of()) ? 1 :
                    engine.probability(QueryLineage.dnf(dnf));
        }
        return new Table(scope, cells);
    }

    private static void checkWidth(int size) {
        if (size > MAX_WIDTH) throw new NotComputed("Query lineage exceeds its shared table width");
    }
}
