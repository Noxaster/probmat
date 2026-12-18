package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.QueryRewriter.*;
import static org.probmat.planner.RuleModel.*;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import java.util.Set;

import org.junit.jupiter.api.Test;

/** The incremental union against minimizing the whole union after every addition. */
public class TestMinimalUnion {
    private static final String[] TERMS = {"?a", "?b", "?c", "?d", "?u0", "?u1", "?u10", "?u2", "#a", "#c"};

    private static Set<Atom> query(Random random, int relations) {
        List<Atom> atoms = new ArrayList<>();
        for (int i = 1 + random.nextInt(4); i > 0; i--) {
            int relation = random.nextInt(relations);
            List<String> terms = new ArrayList<>();
            for (int j = relation % 2; j >= 0; j--) terms.add(TERMS[random.nextInt(TERMS.length)]);
            atoms.add(new Atom("R" + relation, terms));
        }
        return cq(atoms);
    }

    private int renamedAgain;

    private void compare(long seed, int relations, int rounds, int batch) {
        Random random = new Random(seed);
        MinimalUnion union = new MinimalUnion();
        List<Set<Atom>> reference = new ArrayList<>();
        for (int round = 0; round < rounds; round++) {
            List<Set<Atom>> added = new ArrayList<>();
            for (int i = random.nextInt(batch + 1); i > 0; i--) added.add(query(random, relations));
            List<Set<Atom>> merged = new ArrayList<>(reference);
            merged.addAll(added);
            reference = minimize(merged, false, new Budget(Long.MAX_VALUE));
            union.addAll(added);
            // Canonicalizing twice can give another naming; the union must then show the second one after the next addition.
            for (Set<Atom> kept : reference) if (!canon(kept).equals(kept)) renamedAgain++;
            String where = "seed " + seed + " round " + round;
            assertEquals(reference.toString(), union.queries().toString(), where);
            ContainmentIndex index = new ContainmentIndex(reference);
            for (int i = 0; i < 20; i++) {
                Set<Atom> probe = query(random, relations);
                for (boolean freshOnly : new boolean[] {false, true}) {
                    Budget expected = new Budget(Long.MAX_VALUE), actual = new Budget(Long.MAX_VALUE);
                    assertEquals(index.absorbs(probe, freshOnly, expected), union.absorbs(probe, freshOnly, actual), where);
                    assertEquals(expected.spent(), actual.spent(), where);
                }
            }
        }
    }

    @Test public void additionsGiveTheUnionOfMinimizingEverything() {
        for (long seed = 0; seed < 300; seed++) compare(seed, 2 + (int)(seed % 5), 25, 4);
        assertTrue(renamedAgain > 0);
    }

    @Test public void manySymbolSetsUseTheSubsetLookup() {
        for (long seed = 0; seed < 20; seed++) compare(1000 + seed, 12, 40, 12);
    }
}
