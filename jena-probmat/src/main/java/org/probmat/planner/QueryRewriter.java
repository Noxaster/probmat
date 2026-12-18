package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.BiPredicate;
import java.util.function.Predicate;

/** Backward rewriting with containment, hierarchy checks and deterministic work limits. */
final class QueryRewriter {
    record Rewriting(List<Set<Atom>> queries, String status) {}
    record Safety(String kind, Set<String> inverted) {}

    static final class Limit extends RuntimeException {
        Limit() { super("planner work limit exceeded"); }
    }
    static final class Budget {
        private final long limit;
        private long spent;
        boolean capped = true;
        Budget(long limit) { this.limit = limit; }
        void take() { if (++spent > limit && capped) throw new Limit(); }
        long spent() { return spent; }
    }

    static final class ContainmentIndex {
        private final Map<Set<String>, List<Set<Atom>>> bySymbols = new LinkedHashMap<>();
        ContainmentIndex(Collection<Set<Atom>> queries) {
            for (Set<Atom> query : queries) bySymbols.computeIfAbsent(symbols(query), k -> new ArrayList<>()).add(query);
        }
        boolean absorbs(Set<Atom> query, boolean freshOnly, Budget budget) {
            return anyCandidate(bySymbols, symbols(query), candidate -> hom(candidate, query, freshOnly, budget));
        }
    }

    /**
     * The union that {@link #minimize} keeps of everything added so far. A query that stays is not visited again when
     * others are added, so a long sequence of small additions costs their size and not the size of the union each time.
     * The queries, their order and the work counted by {@link #absorbs} equal those of minimizing the previous union
     * with the additions and indexing the result.
     */
    static final class MinimalUnion {
        private final TreeMap<String, Set<Atom>> queries = new TreeMap<>();
        private final Map<Set<String>, TreeMap<String, Set<Atom>>> bySymbols = new HashMap<>();
        /** The symbol sets in the order of their first query. */
        private final TreeMap<String, Set<String>> symbolOrder = new TreeMap<>();
        private final Map<String, Set<Set<String>>> symbolSets = new HashMap<>();
        /** Queries that canonicalization would still rename: minimizing again replaces them. */
        private final Set<String> renamed = new TreeSet<>();

        List<Set<Atom>> queries() { return List.copyOf(queries.values()); }

        void addAll(Collection<Set<Atom>> added) {
            Budget budget = new Budget(Long.MAX_VALUE);
            List<Set<Atom>> input = new ArrayList<>();
            for (String text : renamed) input.add(remove(text));
            renamed.clear();
            input.addAll(added);
            // The kept queries are pairwise incomparable, so only a new query can remove one of them.
            TreeMap<String, Set<Atom>> fresh = new TreeMap<>();
            for (Set<Atom> query : input) {
                Set<Atom> canonical = canon(core(query, false, budget));
                if (!queries.containsKey(canonical.toString())) fresh.put(canonical.toString(), canonical);
            }
            Map<Set<String>, List<Map.Entry<String, Set<Atom>>>> freshBySymbols = new LinkedHashMap<>();
            for (var entry : fresh.entrySet()) freshBySymbols.computeIfAbsent(symbols(entry.getValue()), k -> new ArrayList<>()).add(entry);
            Set<String> dropped = new TreeSet<>();
            List<Map.Entry<String, Set<Atom>>> kept = new ArrayList<>();
            for (var entry : fresh.entrySet()) {
                Set<String> symbols = symbols(entry.getValue());
                for (Set<String> key : supersets(symbols)) for (var other : bySymbols.get(key).entrySet()) {
                    if (subsumes(entry, other, budget)) dropped.add(other.getKey());
                }
                boolean drop = false;
                for (Set<String> key : subsets(symbols)) {
                    for (var other : bySymbols.get(key).entrySet()) if (subsumes(other, entry, budget)) { drop = true; break; }
                    if (drop) break;
                }
                if (!drop) drop = anyCandidate(freshBySymbols, symbols, other -> !other.getKey().equals(entry.getKey()) && subsumes(other, entry, budget));
                if (!drop) kept.add(entry);
            }
            dropped.forEach(this::remove);
            for (var entry : kept) {
                insert(entry.getKey(), entry.getValue());
                if (!canon(core(entry.getValue(), false, budget)).equals(entry.getValue())) renamed.add(entry.getKey());
            }
        }

        /** Whether {@code other} removes {@code query} from a union with both. */
        private static boolean subsumes(Map.Entry<String, Set<Atom>> other, Map.Entry<String, Set<Atom>> query, Budget budget) {
            return hom(other.getValue(), query.getValue(), false, budget)
                    && (other.getKey().compareTo(query.getKey()) < 0 || !hom(query.getValue(), other.getValue(), false, budget));
        }

        boolean absorbs(Set<Atom> query, boolean freshOnly, Budget budget) {
            Set<String> predicates = symbols(query);
            if (predicates.size() >= 31 || bySymbols.size() < (1L << predicates.size())) {
                for (Set<String> key : symbolOrder.values()) if (predicates.containsAll(key)) {
                    for (Set<Atom> candidate : bySymbols.get(key).values()) if (hom(candidate, query, freshOnly, budget)) return true;
                }
                return false;
            }
            return anySubset(predicates.stream().sorted().toList(), predicates.size(), subset -> {
                TreeMap<String, Set<Atom>> candidates = bySymbols.get(subset);
                if (candidates != null) for (Set<Atom> candidate : candidates.values()) if (hom(candidate, query, freshOnly, budget)) return true;
                return false;
            });
        }

        private List<Set<String>> subsets(Set<String> symbols) {
            List<Set<String>> out = new ArrayList<>();
            if (symbols.size() >= 31 || bySymbols.size() < (1L << symbols.size())) {
                for (Set<String> key : bySymbols.keySet()) if (symbols.containsAll(key)) out.add(key);
            } else anySubset(List.copyOf(symbols), symbols.size(), subset -> {
                if (bySymbols.containsKey(subset)) out.add(new LinkedHashSet<>(subset));
                return false;
            });
            return out;
        }

        private List<Set<String>> supersets(Set<String> symbols) {
            Collection<Set<String>> candidates = bySymbols.keySet();
            for (String symbol : symbols) {
                Set<Set<String>> with = symbolSets.getOrDefault(symbol, Set.of());
                if (with.size() < candidates.size()) candidates = with;
            }
            return candidates.stream().filter(key -> key.containsAll(symbols)).toList();
        }

        private void insert(String text, Set<Atom> query) {
            queries.put(text, query);
            Set<String> key = symbols(query);
            TreeMap<String, Set<Atom>> group = bySymbols.get(key);
            if (group == null) {
                bySymbols.put(key, group = new TreeMap<>());
                for (String symbol : key) symbolSets.computeIfAbsent(symbol, k -> new HashSet<>()).add(key);
            } else symbolOrder.remove(group.firstKey());
            group.put(text, query);
            symbolOrder.put(group.firstKey(), key);
        }

        private Set<Atom> remove(String text) {
            Set<Atom> query = queries.remove(text);
            Set<String> key = symbols(query);
            TreeMap<String, Set<Atom>> group = bySymbols.get(key);
            symbolOrder.remove(group.firstKey());
            group.remove(text);
            if (group.isEmpty()) {
                bySymbols.remove(key);
                for (String symbol : key) symbolSets.get(symbol).remove(key);
            } else symbolOrder.put(group.firstKey(), key);
            return query;
        }
    }

    private static <T> boolean anyCandidate(Map<Set<String>, List<T>> index, Set<String> predicates, Predicate<T> test) {
        if (predicates.size() >= 31 || index.size() < (1L << predicates.size())) {
            for (var entry : index.entrySet()) if (predicates.containsAll(entry.getKey())) {
                for (T candidate : entry.getValue()) if (test.test(candidate)) return true;
            }
            return false;
        }
        return anySubset(predicates.stream().sorted().toList(), predicates.size(), subset -> {
            for (T candidate : index.getOrDefault(subset, List.of())) if (test.test(candidate)) return true;
            return false;
        });
    }

    static <T> boolean anySubset(List<T> items, int maxSize, Predicate<Set<T>> test) {
        for (int size = 0; size <= maxSize; size++) {
            if (anySubset(items, size, 0, new LinkedHashSet<>(), test)) return true;
        }
        return false;
    }

    private static <T> boolean anySubset(List<T> items, int remaining, int start, Set<T> selected, Predicate<Set<T>> test) {
        if (remaining == 0) return test.test(selected);
        for (int i = start; i <= items.size() - remaining; i++) {
            T item = items.get(i);
            selected.add(item);
            boolean found = anySubset(items, remaining - 1, i + 1, selected, test);
            selected.remove(item);
            if (found) return true;
        }
        return false;
    }

    private final List<RuleSpec> rules;
    private final Map<String, List<RuleSpec>> byHead = new HashMap<>();
    private final Map<String, Set<String>> dependencies = new HashMap<>();
    private final Map<String, Set<String>> reachCache = new HashMap<>();
    private final Map<String, List<BodyPosition>> byBody = new HashMap<>();
    private final Map<Set<Atom>, Boolean> bottomCache = new HashMap<>();
    private long fresh;
    private record BodyPosition(RuleSpec rule, int index) {}

    QueryRewriter(List<RuleSpec> rules) {
        this.rules = rules;
        for (RuleSpec rule : rules) if (!rule.head().relation().equals(BOT)) {
            byHead.computeIfAbsent(rule.head().relation(), k -> new ArrayList<>()).add(rule);
            // Builtin tests (@...) are not relations: nothing derives or records them.
            Set<String> body = symbols(rule.body());
            body.removeIf(symbol -> symbol.startsWith("@"));
            dependencies.computeIfAbsent(rule.head().relation(), k -> new LinkedHashSet<>()).addAll(body);
        }
        for (RuleSpec rule : rules) for (int i = 0; i < rule.body().size(); i++) {
            byBody.computeIfAbsent(rule.body().get(i).relation(), k -> new ArrayList<>()).add(new BodyPosition(rule, i));
        }
    }

    Set<String> reach(String relation) {
        Set<String> cached = reachCache.get(relation);
        if (cached != null) return cached;
        Set<String> seen = new java.util.TreeSet<>();
        List<String> queue = new ArrayList<>(List.of(relation));
        for (int i = 0; i < queue.size(); i++) {
            String r = queue.get(i);
            if (seen.add(r)) queue.addAll(dependencies.getOrDefault(r, Set.of()));
        }
        Set<String> result = java.util.Collections.unmodifiableSet(seen);
        reachCache.put(relation, result);
        return result;
    }

    String level(String relation, Rewriting rewriting) {
        if (rewriting.status.equals("bounded")) {
            if (rewriting.queries.stream().allMatch(c -> c.size() == 1)) return "L0";
            return switch (safety(rewriting.queries).kind) {
                case "safe" -> "L1-safe";
                case "inversion" -> "L1-inversion";
                default -> "L1-nonhier";
            };
        }
        Set<String> ancestors = reach(relation);
        boolean recursive = rules.stream().anyMatch(r -> r.body().size() > 1 && ancestors.contains(r.head().relation())
                && r.body().stream().anyMatch(a -> reach(a.relation()).contains(r.head().relation())));
        return recursive ? "L2" : "L1-undetermined";
    }

    Rewriting unfold(String relation, int arity) {
        return unfold(List.of(cq(List.of(new Atom(relation, arity == 1 ? List.of("#a") : List.of("#a", "#c"))))), 5, 300, 2_000_000);
    }

    Rewriting unfold(List<Set<Atom>> start, int maxAtoms, int maxQueries, long steps) {
        return unfold(start, 40, maxAtoms, maxQueries, new Budget(steps), null);
    }

    Rewriting unfold(List<Set<Atom>> start, int maxDepth, int maxAtoms, int maxQueries, Budget budget,
                     BiPredicate<Set<Atom>, Budget> prune) {
        budget.capped = start.stream().anyMatch(c -> c.size() > 1);
        try {
            return unfoldWithinBudget(start, maxDepth, maxAtoms, maxQueries, budget, prune);
        } catch (Limit ex) {
            return new Rewriting(start, "not-stable");
        }
    }

    private Rewriting unfoldWithinBudget(List<Set<Atom>> start, int maxDepth, int maxAtoms, int maxQueries,
                                         Budget budget, BiPredicate<Set<Atom>, Budget> prune) {
        List<Set<Atom>> queries = minimize(start, false, budget);
        List<Set<Atom>> frontier = queries;
        boolean truncated = false;
        for (int depth = 1; ; depth++) {
            boolean single = queries.stream().allMatch(c -> c.size() == 1);
            budget.capped = !single;
            if (!single && depth > maxDepth) return new Rewriting(queries, truncated ? "truncated" : "not-stable");
            if (!single && queries.size() > maxQueries) return new Rewriting(queries, "not-stable");
            ContainmentIndex index = new ContainmentIndex(queries);
            List<Set<Atom>> added = new ArrayList<>();
            try {
                for (Set<Atom> query : frontier) for (Atom atom : query) {
                    for (RuleSpec rule : byHead.getOrDefault(atom.relation(), List.of())) {
                        budget.take();
                        Set<Atom> next = expand(query, atom, rule);
                        if (next == null) continue;
                        next = core(next, false, budget);
                        if (index.absorbs(next, false, budget)) continue;
                        if (prune != null && prune.test(next, budget)) continue;
                        if (next.size() > maxAtoms) { truncated = true; continue; }
                        if (next.size() > 1) budget.capped = true;
                        added.add(next);
                    }
                }
                if (added.isEmpty()) return new Rewriting(queries, truncated ? "truncated" : "bounded");
                List<Set<Atom>> merged = new ArrayList<>(queries);
                merged.addAll(added);
                merged = minimize(merged, false, budget);
                Set<Set<Atom>> old = new HashSet<>(queries);
                frontier = merged.stream().filter(c -> !old.contains(c)).toList();
                queries = merged;
                if (frontier.isEmpty()) return new Rewriting(queries, truncated ? "truncated" : "bounded");
            } catch (Limit ex) {
                return new Rewriting(queries, "not-stable");
            }
        }
    }

    private Set<Atom> expand(Set<Atom> query, Atom atom, RuleSpec rule) {
        if (atom.terms().size() != rule.head().terms().size()) return null;
        Map<String, String> substitution = new LinkedHashMap<>();
        Map<String, String> parent = new HashMap<>();
        for (int i = 0; i < atom.terms().size(); i++) {
            String head = rule.head().terms().get(i), term = atom.terms().get(i);
            if (head.startsWith("#")) {
                if (!unify(parent, head, term)) return null;
            } else if (substitution.containsKey(head)) {
                if (!unify(parent, substitution.get(head), term)) return null;
            } else substitution.put(head, term);
        }
        for (Atom body : rule.body()) for (String term : body.terms()) {
            if (!term.startsWith("#")) substitution.computeIfAbsent(term, k -> "?v" + fresh++);
        }
        List<Atom> out = new ArrayList<>();
        for (Atom other : query) if (!other.equals(atom)) out.add(other.map(t -> find(parent, t)));
        for (Atom body : rule.body()) out.add(body.map(t -> t.startsWith("#") ? t : find(parent, substitution.get(t))));
        return cq(out);
    }

    private static String find(Map<String, String> parent, String x) {
        String p = parent.get(x);
        if (p == null || p.equals(x)) return x;
        String root = find(parent, p);
        parent.put(x, root);
        return root;
    }
    private static boolean unify(Map<String, String> parent, String a, String b) {
        a = find(parent, a); b = find(parent, b);
        if (a.equals(b)) return true;
        if (a.startsWith("#") && b.startsWith("#")) return false;
        if (a.startsWith("#")) parent.put(b, a); else parent.put(a, b);
        return true;
    }

    static boolean hom(Set<Atom> source, Set<Atom> target, boolean freshOnly, Budget budget) {
        if (!symbols(target).containsAll(symbols(source))) return false;
        budget.take();
        List<Atom> ordered = source.stream().sorted(Comparator.comparingLong((Atom a) -> a.terms().stream().filter(RuleModel::variable).count()).reversed().thenComparing(Comparator.naturalOrder())).toList();
        Map<String, List<Atom>> byRelation = new HashMap<>();
        for (Atom atom : target) byRelation.computeIfAbsent(atom.relation(), k -> new ArrayList<>()).add(atom);
        return match(ordered, 0, byRelation, new HashMap<>(), freshOnly, budget);
    }
    private static boolean match(List<Atom> source, int index, Map<String, List<Atom>> target, Map<String, String> substitution,
                                 boolean freshOnly, Budget budget) {
        if (index == source.size()) return true;
        Atom atom = source.get(index);
        for (Atom candidate : target.getOrDefault(atom.relation(), List.of())) {
            if (atom.terms().size() != candidate.terms().size()) continue;
            budget.take();
            Map<String, String> next = new HashMap<>(substitution);
            boolean ok = true;
            for (int i = 0; i < atom.terms().size(); i++) {
                String from = atom.terms().get(i), to = candidate.terms().get(i);
                if (variable(from)) {
                    if (freshOnly && !variable(to)) { ok = false; break; }
                    if (!next.computeIfAbsent(from, k -> to).equals(to)) { ok = false; break; }
                } else if (!from.equals(to)) { ok = false; break; }
            }
            if (ok && match(source, index + 1, target, next, freshOnly, budget)) return true;
        }
        return false;
    }
    static Set<Atom> core(Set<Atom> query, boolean freshOnly, Budget budget) {
        boolean changed = true;
        while (changed) {
            changed = false;
            for (Atom atom : query.stream().sorted().toList()) {
                Set<Atom> smaller = new LinkedHashSet<>(query);
                smaller.remove(atom);
                if (!smaller.isEmpty() && hom(query, smaller, freshOnly, budget)) {
                    query = cq(smaller); changed = true; break;
                }
            }
        }
        return query;
    }
    static Set<Atom> canon(Set<Atom> query) {
        Map<String, String> renaming = new LinkedHashMap<>();
        List<Atom> order = query.stream().sorted(Comparator.comparing((Atom a) -> a.map(t -> variable(t) ? "?" : t)).thenComparing(Comparator.naturalOrder())).toList();
        return cq(order.stream().map(a -> a.map(t -> variable(t) ? renaming.computeIfAbsent(t, k -> "?u" + renaming.size()) : t)).toList());
    }
    static boolean absorbed(Set<Atom> query, List<Set<Atom>> union, boolean freshOnly, Budget budget) {
        for (Set<Atom> other : union) if (hom(other, query, freshOnly, budget)) return true;
        return false;
    }
    static List<Set<Atom>> minimize(Collection<Set<Atom>> union, boolean freshOnly, Budget budget) {
        Set<Set<Atom>> distinct = new LinkedHashSet<>();
        for (Set<Atom> query : union) distinct.add(canon(core(query, freshOnly, budget)));
        List<Set<Atom>> ordered = distinct.stream().sorted(Comparator.comparing(Object::toString)).toList();
        Map<Set<String>, List<Integer>> index = new LinkedHashMap<>();
        for (int i = 0; i < ordered.size(); i++) index.computeIfAbsent(symbols(ordered.get(i)), k -> new ArrayList<>()).add(i);
        List<Set<Atom>> keep = new ArrayList<>();
        for (int i = 0; i < ordered.size(); i++) {
            int current = i;
            boolean drop = anyCandidate(index, symbols(ordered.get(i)), j -> current != j
                    && hom(ordered.get(j), ordered.get(current), freshOnly, budget)
                    && (j < current || !hom(ordered.get(current), ordered.get(j), freshOnly, budget)));
            if (!drop) keep.add(ordered.get(i));
        }
        return keep;
    }

    static Safety safety(List<Set<Atom>> queries) {
        Map<String, Set<Integer>> orientation = new HashMap<>();
        for (Set<Atom> query : queries) {
            List<Atom> atoms = new ArrayList<>(query);
            Map<String, Set<Integer>> occurrences = new HashMap<>();
            for (int i = 0; i < atoms.size(); i++) for (String term : atoms.get(i).terms()) {
                if (variable(term)) occurrences.computeIfAbsent(term, k -> new HashSet<>()).add(i);
            }
            for (Set<Integer> a : occurrences.values()) for (Set<Integer> b : occurrences.values()) {
                if (!a.containsAll(b) && !b.containsAll(a) && intersects(a, b)) return new Safety("non-hierarchical", Set.of());
            }
            for (Atom atom : atoms) if (atom.terms().size() == 2 && atom.terms().stream().allMatch(RuleModel::variable)) {
                Set<Integer> a = occurrences.get(atom.terms().get(0)), b = occurrences.get(atom.terms().get(1));
                if (!a.equals(b)) {
                    if (a.containsAll(b)) orientation.computeIfAbsent(atom.relation(), k -> new HashSet<>()).add(1);
                    if (b.containsAll(a)) orientation.computeIfAbsent(atom.relation(), k -> new HashSet<>()).add(-1);
                }
            }
        }
        Set<String> inverted = new java.util.TreeSet<>();
        orientation.forEach((p, directions) -> { if (directions.size() > 1) inverted.add(p); });
        return new Safety(inverted.isEmpty() ? "safe" : "inversion", inverted);
    }
    static boolean intersects(Collection<?> a, Collection<?> b) { return a.stream().anyMatch(b::contains); }

    boolean entailsBottom(Set<Atom> query) {
        Set<Atom> key = canon(query);
        Boolean cached = bottomCache.get(key);
        if (cached != null) return cached;
        Map<String, Set<Atom>> facts = new HashMap<>();
        List<Atom> agenda = new ArrayList<>();
        for (Atom atom : key) addFact(atom, facts, agenda);
        for (int cursor = 0; cursor < agenda.size(); cursor++) {
            Atom fact = agenda.get(cursor);
            for (BodyPosition position : byBody.getOrDefault(fact.relation(), List.of())) {
                RuleSpec rule = position.rule();
                Map<String, String> seed = bind(rule.body().get(position.index()), fact, Map.of());
                if (seed == null) continue;
                List<Map<String, String>> matches = new ArrayList<>(List.of(seed));
                for (int i = 0; i < rule.body().size() && !matches.isEmpty(); i++) {
                    if (i == position.index()) continue;
                    Atom atom = rule.body().get(i);
                    List<Map<String, String>> next = new ArrayList<>();
                    for (Map<String, String> binding : matches) for (Atom candidate : facts.getOrDefault(atom.relation(), Set.of())) {
                        Map<String, String> joined = bind(atom, candidate, binding);
                        if (joined != null) next.add(joined);
                    }
                    matches = next;
                }
                if (!matches.isEmpty() && rule.head().relation().equals(BOT)) {
                    bottomCache.put(key, true);
                    return true;
                }
                for (Map<String, String> binding : matches) {
                    addFact(rule.head().map(t -> t.startsWith("#") ? t : binding.get(t)), facts, agenda);
                }
            }
        }
        bottomCache.put(key, false);
        return false;
    }

    private static Map<String, String> bind(Atom pattern, Atom fact, Map<String, String> binding) {
        if (pattern.terms().size() != fact.terms().size()) return null;
        Map<String, String> out = new HashMap<>(binding);
        for (int i = 0; i < pattern.terms().size(); i++) {
            String term = pattern.terms().get(i), value = fact.terms().get(i);
            if (term.startsWith("#") ? !term.equals(value) : !out.computeIfAbsent(term, k -> value).equals(value)) return null;
        }
        return out;
    }

    private static void addFact(Atom fact, Map<String, Set<Atom>> facts, List<Atom> agenda) {
        if (facts.computeIfAbsent(fact.relation(), k -> new LinkedHashSet<>()).add(fact)) agenda.add(fact);
    }
}
