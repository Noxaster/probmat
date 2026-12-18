package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.RuleModel.*;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;

import org.junit.jupiter.api.Test;

public class TestPlannerOptimizations {
    @Test public void indexedComponentsKeepTransitiveLinksAndIsolatedItems() {
        Random random = new Random(1407);
        for (int attempt = 0; attempt < 100; attempt++) {
            List<Integer> items = new ArrayList<>();
            Map<Integer, Set<Integer>> keys = new HashMap<>();
            for (int i = 0; i < 40; i++) {
                items.add(i);
                Set<Integer> selected = new LinkedHashSet<>();
                for (int j = 0; j < random.nextInt(5); j++) selected.add(random.nextInt(30));
                keys.put(i, selected);
            }
            AtomicInteger reads = new AtomicInteger();
            var actual = LiftedCompiler.componentsBy(items, i -> { reads.incrementAndGet(); return keys.get(i); });
            var expected = LiftedCompiler.components(items, (a, b) -> QueryRewriter.intersects(keys.get(a), keys.get(b)));
            assertEquals(expected.stream().map(HashSet::new).toList(), actual.stream().map(HashSet::new).toList());
            assertEquals(items.size(), reads.get());
            for (List<Integer> group : actual) assertEquals(group.stream().sorted().toList(), group);
        }
    }

    @Test public void indexedContainmentAgreesWithDirectHomomorphisms() {
        Random random = new Random(853);
        for (int attempt = 0; attempt < 150; attempt++) {
            List<Set<Atom>> union = new ArrayList<>();
            for (int i = 0; i < 35; i++) union.add(randomQuery(random));
            if (attempt % 10 == 0) union.add(Set.of());
            var index = new QueryRewriter.ContainmentIndex(union);
            for (boolean fresh : List.of(false, true)) for (int i = 0; i < 8; i++) {
                Set<Atom> query = randomQuery(random);
                var budget = new QueryRewriter.Budget(10_000_000);
                boolean expected = union.stream().anyMatch(c -> QueryRewriter.hom(c, query, fresh, budget));
                assertEquals(expected, index.absorbs(query, fresh, budget));
            }
        }
        Set<Atom> wide = new LinkedHashSet<>();
        for (int i = 0; i < 40; i++) wide.add(new Atom("R" + i, List.of("#a")));
        var index = new QueryRewriter.ContainmentIndex(List.of(Set.of(new Atom("R39", List.of("?x")))));
        assertTrue(index.absorbs(wide, false, new QueryRewriter.Budget(1_000)));
    }

    @Test public void compiledGroundUnionsAgreeWithPossibleWorldEnumeration() {
        List<Atom> atoms = new ArrayList<>();
        Map<Atom, Double> probabilities = new HashMap<>();
        for (int i = 0; i < 7; i++) {
            Atom atom = new Atom("R" + i, List.of("#a"));
            atoms.add(atom); probabilities.put(atom, 0.15 + 0.1 * i);
        }
        List<List<Set<Atom>>> cases = new ArrayList<>();
        cases.add(List.of());
        cases.add(List.of(Set.of()));
        cases.add(List.of(Set.of(atoms.get(0), atoms.get(2)), Set.of(atoms.get(0), atoms.get(3)),
                Set.of(atoms.get(1), atoms.get(2)), Set.of(atoms.get(1), atoms.get(3))));
        Random random = new Random(2015);
        for (int attempt = 0; attempt < 120; attempt++) {
            List<Set<Atom>> union = new ArrayList<>();
            int count = 1 + random.nextInt(15);
            for (int i = 0; i < count; i++) {
                Set<Atom> query = new LinkedHashSet<>();
                for (Atom atom : atoms) if (random.nextBoolean()) query.add(atom);
                union.add(query);
            }
            cases.add(union);
        }
        for (List<Set<Atom>> union : cases) {
            double expected = 0;
            for (int mask = 0; mask < (1 << atoms.size()); mask++) {
                Set<Atom> world = new HashSet<>();
                double weight = 1;
                for (int i = 0; i < atoms.size(); i++) {
                    Atom atom = atoms.get(i);
                    boolean present = (mask & (1 << i)) != 0;
                    if (present) world.add(atom);
                    weight *= present ? probabilities.get(atom) : 1 - probabilities.get(atom);
                }
                if (union.stream().anyMatch(world::containsAll)) expected += weight;
            }
            for (boolean guarded : List.of(false, true)) {
                var plan = new LiftedCompiler(guarded).compile(union, List.of("#a"));
                assertEquals(expected, probability(plan, probabilities), 1e-12, union.toString());
            }
        }
    }

    private static Set<Atom> randomQuery(Random random) {
        String[] terms = {"?x", "?y", "?z", "#a", "#c"};
        Set<Atom> query = new LinkedHashSet<>();
        int count = 1 + random.nextInt(4);
        for (int i = 0; i < count; i++) query.add(new Atom("R" + random.nextInt(8),
                List.of(terms[random.nextInt(terms.length)], terms[random.nextInt(terms.length)])));
        return query;
    }

    private static double probability(LiftedCompiler.Node node, Map<Atom, Double> probabilities) {
        if (node instanceof LiftedCompiler.Constant c) return c.value();
        if (node instanceof LiftedCompiler.Fact f) return probabilities.get(f.atom());
        if (node instanceof LiftedCompiler.Junction j) {
            double product = 1;
            for (var child : j.children()) {
                double p = probability(child, probabilities);
                product *= j.kind().equals("and") ? p : 1 - p;
            }
            return j.kind().equals("and") ? product : 1 - product;
        }
        if (node instanceof LiftedCompiler.Sum s) return s.children().stream()
                .mapToDouble(w -> w.coefficient() * probability(w.child(), probabilities)).sum();
        if (node instanceof LiftedCompiler.Shannon s) {
            double p = probabilities.get(s.atom());
            return p * probability(s.hi(), probabilities) + (1 - p) * probability(s.lo(), probabilities);
        }
        throw new AssertionError("Unexpected projection in a ground plan");
    }
}
