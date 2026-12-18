package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;
import static org.probmat.planner.QueryRewriter.*;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiPredicate;
import java.util.function.Function;

/** Compiles the supported star UCQs into independent products, unions and projections. */
final class LiftedCompiler {
    interface Node { Object json(); }
    record Constant(int value) implements Node {
        public Object json() { return object("k", "const", "v", value); }
    }
    record Fact(Atom atom) implements Node {
        public Object json() { return object("k", "fact", "atom", atom.json()); }
    }
    record Junction(String kind, List<Node> children) implements Node {
        public Object json() { return object("k", kind, "c", children.stream().map(Node::json).toList()); }
    }
    record Weighted(int coefficient, Node child) {}
    record Sum(List<Weighted> children) implements Node {
        public Object json() { return object("k", "sum", "c", children.stream().map(w -> List.of(w.coefficient, w.child.json())).toList()); }
    }
    record Shannon(Atom atom, Node hi, Node lo) implements Node {
        public Object json() { return object("k", "shannon", "atom", atom.json(), "hi", hi.json(), "lo", lo.json()); }
    }
    /**
     * An independent projection on the new constant {@code variable}; {@code inner} is the UCQ that the child plan
     * computes for one value of it, which the data guards of nested plans unify.
     */
    record Project(String variable, List<Set<Atom>> anchors, List<Set<Atom>> inner, Node child) implements Node {
        public Object json() { return object("k", "project", "d", variable, "anchors", queriesJson(anchors), "c", child.json()); }
    }
    static final class Unsupported extends RuntimeException {
        Unsupported(String message) { super(message); }
    }

    private final boolean guarded;
    /** Whether a guarded projection may leave atoms without its variable, which nesting needs. */
    private final boolean nested;
    /** Whether some projection left atoms without its variable. */
    boolean nestedProjection;
    private final Budget budget = new Budget(2_000_000);
    private int nextProjection;
    final Set<String> inverted = new java.util.TreeSet<>();

    LiftedCompiler(boolean guarded) { this(guarded, false); }

    LiftedCompiler(boolean guarded, boolean nested) {
        this.guarded = guarded;
        this.nested = guarded && nested;
    }

    Node compile(List<Set<Atom>> union, List<String> scope) {
        return plan(shatter(union, scope).stream().map(LiftedCompiler::units).toList(), scope);
    }

    private List<Set<Atom>> shatter(List<Set<Atom>> union, List<String> scope) {
        List<Set<Atom>> expanded = new ArrayList<>();
        for (Set<Atom> query : union) {
            Set<String> variables = new java.util.TreeSet<>();
            query.forEach(a -> a.terms().stream().filter(RuleModel::variable).forEach(variables::add));
            List<Set<Atom>> current = List.of(query);
            for (String variable : variables) {
                List<Set<Atom>> next = new ArrayList<>();
                for (Set<Atom> c : current) {
                    budget.take();
                    next.add(c);
                    for (String constant : scope) next.add(map(c, t -> t.equals(variable) ? constant : t));
                }
                current = next;
                if (current.size() > 100_000) throw new Limit();
            }
            expanded.addAll(current);
        }
        return minimize(expanded, true, budget);
    }

    private static Set<Set<Atom>> units(Set<Atom> query) {
        List<Atom> atoms = query.stream().sorted().toList();
        Set<Set<Atom>> out = new LinkedHashSet<>();
        for (List<Atom> group : components(atoms, (a, b) -> a.terms().stream().anyMatch(t -> variable(t) && b.terms().contains(t)))) {
            out.add(canon(cq(group)));
        }
        return out;
    }
    private static Atom type(Atom atom) { return atom.map(t -> variable(t) ? "*" : t); }
    private static Set<Atom> types(Collection<Set<Atom>> units) {
        Set<Atom> out = new HashSet<>();
        units.forEach(u -> u.forEach(a -> out.add(type(a))));
        return out;
    }
    static <T> List<List<T>> components(List<T> items, BiPredicate<T, T> linked) {
        List<List<T>> out = new ArrayList<>();
        boolean[] used = new boolean[items.size()];
        for (int i = 0; i < items.size(); i++) if (!used[i]) {
            List<T> group = new ArrayList<>();
            group.add(items.get(i)); used[i] = true;
            for (int j = 0; j < group.size(); j++) for (int k = 0; k < items.size(); k++) {
                if (!used[k] && linked.test(group.get(j), items.get(k))) { group.add(items.get(k)); used[k] = true; }
            }
            out.add(group);
        }
        return out;
    }

    static <T, K> List<List<T>> componentsBy(List<T> items, Function<T, ? extends Collection<K>> keys) {
        int[] parent = new int[items.size()];
        for (int i = 0; i < parent.length; i++) parent[i] = i;
        Map<K, Integer> first = new HashMap<>();
        for (int i = 0; i < items.size(); i++) for (K key : keys.apply(items.get(i))) {
            Integer previous = first.putIfAbsent(key, i);
            if (previous != null) parent[root(parent, i)] = root(parent, previous);
        }
        Map<Integer, List<T>> groups = new LinkedHashMap<>();
        for (int i = 0; i < items.size(); i++) groups.computeIfAbsent(root(parent, i), k -> new ArrayList<>()).add(items.get(i));
        return new ArrayList<>(groups.values());
    }

    private static int root(int[] parent, int i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }

    private static List<Set<Set<Atom>>> absorb(List<Set<Set<Atom>>> queries) {
        List<Set<Set<Atom>>> unique = new ArrayList<>(new LinkedHashSet<>(queries));
        if (unique.stream().anyMatch(c -> c.size() > 12)) {
            return unique.stream().filter(c -> unique.stream().noneMatch(d -> !c.equals(d) && c.containsAll(d))).toList();
        }
        Set<Set<Set<Atom>>> have = new HashSet<>(unique);
        return unique.stream().filter(c -> !anySubset(sortedUnits(c), c.size() - 1, have::contains)).toList();
    }
    private static List<Set<Atom>> sortedUnits(Collection<Set<Atom>> units) {
        return units.stream().sorted(Comparator.comparing(Object::toString)).toList();
    }
    private static boolean ground(Set<Atom> unit) {
        return unit.stream().allMatch(a -> a.terms().stream().noneMatch(RuleModel::variable));
    }

    private Node plan(List<Set<Set<Atom>>> input, List<String> scope) {
        budget.take();
        List<Set<Set<Atom>>> queries = absorb(input);
        if (queries.isEmpty()) return new Constant(0);
        if (queries.stream().anyMatch(Set::isEmpty)) return new Constant(1);
        List<List<Set<Set<Atom>>>> groups = componentsBy(queries, LiftedCompiler::types);
        if (groups.size() > 1) return new Junction("or", groups.stream().map(g -> plan(g, scope)).toList());
        if (queries.size() == 1) {
            List<List<Set<Atom>>> parts = componentsBy(sortedUnits(queries.get(0)), u -> types(List.of(u)));
            if (parts.size() > 1) return new Junction("and", parts.stream().map(g -> plan(List.of(new LinkedHashSet<>(g)), scope)).toList());
            List<Set<Atom>> group = parts.get(0);
            if (group.size() == 1) {
                if (ground(group.get(0))) return new Fact(group.get(0).iterator().next());
                return project(queries, scope);
            }
            if (group.size() > 16) throw new Unsupported("inclusion-exclusion exceeds 16 units");
            List<Weighted> terms = new ArrayList<>();
            for (int mask = 1; mask < (1 << group.size()); mask++) {
                List<Set<Set<Atom>>> selected = new ArrayList<>();
                for (int i = 0; i < group.size(); i++) if ((mask & (1 << i)) != 0) selected.add(Set.of(group.get(i)));
                terms.add(new Weighted(Integer.bitCount(mask) % 2 == 1 ? 1 : -1, plan(selected, scope)));
            }
            return new Sum(terms);
        }
        List<List<Set<Set<Atom>>>> factored = factor(queries);
        if (factored != null) return new Junction("and", factored.stream().map(part -> plan(part, scope)).toList());
        Set<Set<Atom>> allUnits = new LinkedHashSet<>();
        queries.forEach(allUnits::addAll);
        for (Set<Atom> unit : sortedUnits(allUnits)) if (ground(unit)) {
            List<Set<Set<Atom>>> hi = new ArrayList<>(), lo = new ArrayList<>();
            for (Set<Set<Atom>> query : queries) {
                Set<Set<Atom>> without = new LinkedHashSet<>(query); without.remove(unit); hi.add(without);
                if (!query.contains(unit)) lo.add(query);
            }
            return new Shannon(unit.iterator().next(), plan(hi, scope), plan(lo, scope));
        }
        return project(queries, scope);
    }

    private List<List<Set<Set<Atom>>>> factor(List<Set<Set<Atom>>> queries) {
        Set<Set<Atom>> all = new LinkedHashSet<>();
        queries.forEach(all::addAll);
        List<Set<Atom>> units = sortedUnits(all);
        Map<Set<Atom>, Integer> index = new HashMap<>();
        BitSet[] together = new BitSet[units.size()];
        for (int i = 0; i < units.size(); i++) {
            index.put(units.get(i), i);
            together[i] = new BitSet();
        }
        for (Set<Set<Atom>> query : queries) {
            List<Set<Atom>> members = new ArrayList<>(query);
            for (int i = 0; i < members.size(); i++) for (int j = i + 1; j < members.size(); j++) {
                int a = index.get(members.get(i)), b = index.get(members.get(j));
                together[a].set(b); together[b].set(a);
            }
        }
        List<List<Set<Atom>>> parts = components(units, (a, b) -> !together[index.get(a)].get(index.get(b)));
        if (parts.size() < 2) return null;
        for (int i = 0; i < parts.size(); i++) for (int j = i + 1; j < parts.size(); j++) {
            if (intersects(types(parts.get(i)), types(parts.get(j)))) return null;
        }
        List<List<Set<Set<Atom>>>> projections = new ArrayList<>();
        Set<Set<Set<Atom>>> product = new LinkedHashSet<>(); product.add(Set.of());
        for (List<Set<Atom>> part : parts) {
            Set<Set<Set<Atom>>> distinct = new LinkedHashSet<>();
            for (Set<Set<Atom>> query : queries) {
                Set<Set<Atom>> projection = new LinkedHashSet<>(query); projection.retainAll(part);
                if (projection.isEmpty()) return null;
                distinct.add(projection);
            }
            projections.add(new ArrayList<>(distinct));
            Set<Set<Set<Atom>>> next = new LinkedHashSet<>();
            for (Set<Set<Atom>> a : product) for (Set<Set<Atom>> b : distinct) {
                budget.take();
                Set<Set<Atom>> joined = new LinkedHashSet<>(a); joined.addAll(b); next.add(joined);
                if (next.size() > queries.size()) return null;
            }
            product = next;
        }
        return product.equals(new HashSet<>(queries)) ? projections : null;
    }

    private Node project(List<Set<Set<Atom>>> queries, List<String> scope) {
        List<String> roots = new ArrayList<>();
        List<Set<Atom>> anchors = new ArrayList<>();
        Map<Atom, List<Integer>> positions = new HashMap<>();
        Set<String> localInversions = new HashSet<>();
        for (Set<Set<Atom>> query : queries) {
            if (query.size() != 1) throw new Unsupported("separator over several units");
            Set<Atom> unit = query.iterator().next();
            Set<String> candidates = new HashSet<>();
            Set<Atom> anchor = new LinkedHashSet<>();
            for (Atom atom : unit) if (atom.terms().stream().anyMatch(t -> t.startsWith("#"))) {
                anchor.add(atom); atom.terms().stream().filter(RuleModel::variable).forEach(candidates::add);
            }
            if (candidates.size() != 1) throw new Unsupported("no unique separator");
            String root = candidates.iterator().next();
            if (unit.stream().anyMatch(a -> !a.terms().contains(root))) {
                if (!nested) throw new Unsupported("separator misses an atom");
                nestedProjection = true;
            }
            roots.add(root); anchors.add(cq(anchor));
            for (Atom atom : unit) {
                List<Integer> position = new ArrayList<>();
                for (int i = 0; i < atom.terms().size(); i++) if (atom.terms().get(i).equals(root)) position.add(i);
                List<Integer> previous = positions.putIfAbsent(type(atom), position);
                if (previous != null && !previous.equals(position)) localInversions.add(atom.relation());
            }
        }
        if (!guarded && !localInversions.isEmpty()) throw new Unsupported("inversion has no safe separator");
        inverted.addAll(localInversions);
        String d = "#d" + ++nextProjection;
        List<Set<Atom>> inner = new ArrayList<>(), renamedAnchors = new ArrayList<>();
        for (int i = 0; i < queries.size(); i++) {
            String root = roots.get(i);
            inner.add(map(queries.get(i).iterator().next(), t -> t.equals(root) ? d : t));
            renamedAnchors.add(map(anchors.get(i), t -> t.equals(root) ? d : t));
        }
        List<String> nextScope = new ArrayList<>(scope); nextScope.add(d);
        return new Project(d, renamedAnchors, inner, compile(inner, nextScope));
    }
}
