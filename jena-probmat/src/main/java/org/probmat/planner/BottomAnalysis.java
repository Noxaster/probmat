package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;
import static org.probmat.planner.QueryRewriter.*;

import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

/** Conflict components from signed stars and separately rewritten bottom rules. */
final class BottomAnalysis {
    record Result(List<Map<String, Object>> groups, List<Integer> rules, Set<String> killed,
                  boolean chaseAvailable, String note) {}
    record Limits(int depth, int atoms, int queries, long perRuleSteps, long totalSteps) {}
    private static final Limits DEFAULT_LIMITS = new Limits(40, 12, 100_000, 20_000_000, 200_000_000);
    private record Directed(String relation, int direction) {}
    private record Side(int star, int index) {}
    private record Task(Integer rule, String killedRelation) {}

    private final Ontology ontology;
    private final QueryRewriter rewriter;
    private final Map<String, Rewriting> rewritings;
    private final Limits limits;
    private final List<Integer> bottomRules = new ArrayList<>();
    private final Map<Integer, Set<String>> bodySymbols = new LinkedHashMap<>();
    private final Set<String> dependencies = new TreeSet<>();
    private final Set<String> killed = new TreeSet<>();
    private final Map<String, String> parent = new TreeMap<>();
    private final Map<String, Set<Integer>> orientations = new HashMap<>();
    private final Set<String> nonhierarchical = new TreeSet<>(), coarse = new TreeSet<>();
    private final Map<Directed, List<Side>> sideOf = new HashMap<>();
    private final List<String> notes = new ArrayList<>();
    private final MinimalUnion pool = new MinimalUnion();

    private BottomAnalysis(Ontology ontology, QueryRewriter rewriter, Map<String, Rewriting> rewritings, Limits limits) {
        this.ontology = ontology;
        this.rewriter = rewriter;
        this.rewritings = rewritings;
        this.limits = limits;
        for (int i = 0; i < ontology.rules().size(); i++) {
            RuleSpec rule = ontology.rules().get(i);
            if (!rule.head().relation().equals(BOT)) continue;
            bottomRules.add(i);
            List<Atom> atoms = rule.body().stream().filter(a -> !a.relation().startsWith("@")).toList();
            bodySymbols.put(i, symbols(atoms));
            for (Atom atom : atoms) dependencies.addAll(rewriter.reach(atom.relation()));
        }
    }

    static Result analyze(Ontology ontology, QueryRewriter rewriter) {
        return analyze(ontology, rewriter, new HashMap<>());
    }

    static Result analyze(Ontology ontology, QueryRewriter rewriter, Map<String, Rewriting> rewritings) {
        return analyze(ontology, rewriter, rewritings, DEFAULT_LIMITS);
    }

    static Result analyze(Ontology ontology, QueryRewriter rewriter, Map<String, Rewriting> rewritings, Limits limits) {
        return new BottomAnalysis(ontology, rewriter, rewritings, limits).analyze();
    }

    private Result analyze() {
        if (bottomRules.isEmpty()) return new Result(List.of(), List.of(), Set.of(), false, null);
        boolean constants = ontology.rules().stream().anyMatch(r -> (r.head().relation().equals(BOT) || dependencies.contains(r.head().relation()))
                && java.util.stream.Stream.concat(r.body().stream(), java.util.stream.Stream.of(r.head()))
                .anyMatch(a -> a.relation().startsWith("@") || a.terms().stream().anyMatch(t -> t.startsWith("#"))));
        if (constants) {
            Map<String, Object> group = object("id", "G1", "relations", dependencies, "safe", false,
                    "bot_rules", bottomRules, "coarse", true);
            return new Result(List.of(group), bottomRules, Set.of(), false,
                    "bottom depends on rules with constants or datatype tests; using lineage in one unsafe group");
        }
        for (String relation : dependencies) if (rewriter.entailsBottom(single(relation))) killed.add(relation);
        killed.forEach(r -> link(Set.of(r)));
        List<Task> tasks = new ArrayList<>();
        for (int index : bottomRules) if (!addStar(index)) tasks.add(new Task(index, null));
        for (String relation : killed) tasks.add(new Task(null, relation));
        unfoldTasks(tasks);
        mergeRuleBodies();
        List<Map<String, Object>> groups = new ArrayList<>();
        for (Set<String> relations : components().values().stream().sorted(BottomAnalysis::compareSets).toList()) {
            boolean isCoarse = intersects(relations, coarse);
            boolean safe = !isCoarse && !intersects(relations, nonhierarchical)
                    && relations.stream().noneMatch(r -> orientations.getOrDefault(r, Set.of()).size() > 1);
            List<Integer> indices = bottomRules.stream().filter(i -> intersects(bodySymbols.get(i), relations)).toList();
            Map<String, Object> group = object("id", "G" + (groups.size() + 1), "relations", relations, "safe", safe, "bot_rules", indices);
            if (isCoarse) group.put("coarse", true);
            groups.add(group);
        }
        return new Result(groups, bottomRules, Set.copyOf(killed), true, notes.isEmpty() ? null : String.join("; ", notes));
    }

    private Set<Atom> single(String relation) {
        int arity = ontology.arities().get(relation);
        return cq(List.of(new Atom(relation, arity == 1 ? List.of("?0") : List.of("?0", "?1"))));
    }

    private boolean addStar(int index) {
        List<Atom> body = ontology.rules().get(index).body();
        if (body.size() != 2 || body.stream().anyMatch(a -> a.terms().size() != 1)
                || !body.get(0).terms().equals(body.get(1).terms()) || body.get(0).relation().equals(body.get(1).relation())) return false;
        List<Set<Directed>> sides = new ArrayList<>();
        for (Atom atom : body) {
            Rewriting rewriting = rewritings.computeIfAbsent(atom.relation(), r -> rewriter.unfold(r, 1));
            if (!rewriting.status().equals("bounded")) return false;
            Set<Directed> side = new LinkedHashSet<>();
            for (Set<Atom> query : rewriting.queries()) {
                Directed directed = directed(query);
                if (directed == null) return false;
                side.add(directed);
            }
            sides.add(side);
        }
        for (int i = 0; i < 2; i++) for (Directed directed : sides.get(i)) {
            sideOf.computeIfAbsent(directed, k -> new ArrayList<>()).add(new Side(index, i));
        }
        List<Set<Directed>> live = sides.stream().map(s -> {
            Set<Directed> out = new LinkedHashSet<>(s);
            out.removeIf(d -> killed.contains(d.relation()));
            return out;
        }).toList();
        if (live.stream().noneMatch(Set::isEmpty)) {
            Set<String> relations = new TreeSet<>();
            for (Set<Directed> side : live) for (Directed d : side) {
                relations.add(d.relation());
                if (d.direction() != 0) orientations.computeIfAbsent(d.relation(), k -> new TreeSet<>()).add(d.direction());
            }
            link(relations);
        }
        return true;
    }

    private static Directed directed(Set<Atom> query) {
        if (query.size() != 1) return null;
        Atom atom = query.iterator().next();
        List<String> terms = atom.terms();
        if (terms.equals(List.of("#a"))) return new Directed(atom.relation(), 0);
        if (terms.size() == 2) {
            if (terms.get(0).equals("#a") && variable(terms.get(1))) return new Directed(atom.relation(), 1);
            if (terms.get(1).equals("#a") && variable(terms.get(0))) return new Directed(atom.relation(), -1);
        }
        return null;
    }

    private boolean starMapsInto(Set<Atom> query) {
        Map<String, Set<Directed>> at = new HashMap<>();
        for (Atom atom : query) {
            List<String> terms = atom.terms();
            if (terms.size() == 1) at.computeIfAbsent(terms.get(0), k -> new LinkedHashSet<>()).add(new Directed(atom.relation(), 0));
            else if (terms.size() == 2) {
                at.computeIfAbsent(terms.get(0), k -> new LinkedHashSet<>()).add(new Directed(atom.relation(), 1));
                at.computeIfAbsent(terms.get(1), k -> new LinkedHashSet<>()).add(new Directed(atom.relation(), -1));
            }
        }
        for (Set<Directed> directions : at.values()) {
            Map<Integer, List<Set<Directed>>> hits = new HashMap<>();
            for (Directed directed : directions) for (Side side : sideOf.getOrDefault(directed, List.of())) {
                hits.computeIfAbsent(side.star(), k -> List.of(new LinkedHashSet<>(), new LinkedHashSet<>())).get(side.index()).add(directed);
            }
            for (List<Set<Directed>> hit : hits.values()) {
                if (hit.get(0).isEmpty() || hit.get(1).isEmpty()) continue;
                Set<Directed> both = new LinkedHashSet<>(hit.get(0));
                both.addAll(hit.get(1));
                if (both.size() > 1) return true;
            }
        }
        return false;
    }

    private boolean known(Set<Atom> query, Budget budget) {
        return intersects(symbols(query), killed) || starMapsInto(query) || pool.absorbs(query, false, budget);
    }

    private void unfoldTasks(List<Task> tasks) {
        List<Task> pending = tasks;
        Map<Task, String> failures = new LinkedHashMap<>();
        Map<Task, Integer> seen = new HashMap<>();
        List<Set<Atom>> all = new ArrayList<>(), added = new ArrayList<>();
        long spent = 0;
        while (!pending.isEmpty()) {
            List<Task> failed = new ArrayList<>();
            for (Task task : pending) {
                Set<String> scope = scope(task);
                if (seen.containsKey(task) && added.subList(seen.get(task), added.size()).stream().noneMatch(c -> scope.containsAll(symbols(c)))) {
                    failed.add(task);
                    continue;
                }
                seen.put(task, added.size());
                long remaining = limits.totalSteps() - spent;
                if (remaining <= 0) {
                    failed.add(task); failures.put(task, "spent"); continue;
                }
                Set<Atom> start = task.rule() == null ? single(task.killedRelation())
                        : cq(ontology.rules().get(task.rule()).body().stream().map(a -> a.map(t -> "?" + t)).toList());
                Budget budget = new Budget(Math.min(limits.perRuleSteps(), remaining));
                Rewriting rewriting = rewriter.unfold(List.of(start), limits.depth(), limits.atoms(), limits.queries(), budget, this::known);
                spent += budget.spent();
                if (rewriting.status().equals("bounded")) {
                    all.addAll(rewriting.queries());
                    added.addAll(rewriting.queries());
                    pool.addAll(rewriting.queries());
                    failures.remove(task);
                } else {
                    failed.add(task); failures.put(task, rewriting.status());
                }
            }
            if (failed.size() == pending.size()) break;
            pending = failed;
        }
        for (Set<Atom> query : minimize(all, false, new Budget(Long.MAX_VALUE))) {
            if (intersects(symbols(query), killed) || starMapsInto(query)) continue;
            link(symbols(query));
            addSafety(query);
        }
        for (Task task : tasks) if (failures.containsKey(task)) {
            Set<String> scope = scope(task);
            link(scope); coarse.addAll(scope);
            String what = task.rule() == null ? "the killed relation " + task.killedRelation() : "bottom rule " + task.rule();
            String why = failures.get(task).equals("spent") ? "the bottom analysis work limit was reached"
                    : "its rewriting is " + failures.get(task) + " within the caps";
            notes.add(what + ": " + why + "; its dependencies form one unsafe group");
        }
    }

    private Set<String> scope(Task task) {
        Set<String> out = new TreeSet<>();
        for (String relation : task.rule() == null ? Set.of(task.killedRelation()) : bodySymbols.get(task.rule())) out.addAll(rewriter.reach(relation));
        return out;
    }

    private void addSafety(Set<Atom> query) {
        if (safety(List.of(query)).kind().equals("non-hierarchical")) nonhierarchical.addAll(symbols(query));
        List<Atom> atoms = new ArrayList<>(query);
        Map<String, Set<Integer>> occurrences = new HashMap<>();
        for (int i = 0; i < atoms.size(); i++) for (String term : atoms.get(i).terms()) {
            if (variable(term)) occurrences.computeIfAbsent(term, k -> new TreeSet<>()).add(i);
        }
        for (Atom atom : atoms) if (atom.terms().size() == 2 && atom.terms().stream().allMatch(RuleModel::variable)) {
            Set<Integer> a = occurrences.get(atom.terms().get(0)), b = occurrences.get(atom.terms().get(1));
            if (!a.equals(b)) {
                if (a.containsAll(b)) orientations.computeIfAbsent(atom.relation(), k -> new TreeSet<>()).add(1);
                if (b.containsAll(a)) orientations.computeIfAbsent(atom.relation(), k -> new TreeSet<>()).add(-1);
            }
        }
    }

    private void mergeRuleBodies() {
        boolean changed;
        do {
            changed = false;
            Map<String, Set<String>> components = components();
            for (int index : bottomRules) {
                Set<String> hit = new TreeSet<>();
                for (String relation : bodySymbols.get(index)) if (parent.containsKey(relation)) hit.add(find(relation));
                if (hit.size() == 1) continue;
                Set<String> merged = new TreeSet<>(bodySymbols.get(index));
                for (String root : hit) merged.addAll(components.get(root));
                link(merged); coarse.addAll(merged); changed = true;
                notes.add("bottom rule " + index + ": its body spans " + hit.size() + " groups; they were merged with its relations");
                components = components();
            }
        } while (changed);
    }

    private String find(String relation) {
        parent.putIfAbsent(relation, relation);
        String root = relation;
        while (!parent.get(root).equals(root)) root = parent.get(root);
        while (!relation.equals(root)) {
            String next = parent.get(relation); parent.put(relation, root); relation = next;
        }
        return root;
    }

    private void link(Collection<String> relations) {
        String root = null;
        for (String relation : new TreeSet<>(relations)) {
            if (root == null) root = find(relation);
            else parent.put(find(relation), root);
        }
    }

    private Map<String, Set<String>> components() {
        Map<String, Set<String>> groups = new TreeMap<>();
        for (String relation : new ArrayList<>(parent.keySet())) groups.computeIfAbsent(find(relation), k -> new TreeSet<>()).add(relation);
        return groups;
    }

    private static int compareSets(Set<String> a, Set<String> b) {
        var left = a.iterator(); var right = b.iterator();
        while (left.hasNext() && right.hasNext()) {
            int comparison = left.next().compareTo(right.next());
            if (comparison != 0) return comparison;
        }
        return Integer.compare(a.size(), b.size());
    }
}
