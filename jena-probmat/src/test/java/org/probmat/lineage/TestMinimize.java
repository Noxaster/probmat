package org.probmat.lineage;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Comparator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Random;

import org.junit.jupiter.api.Test;

/** {@link LineageDnf#minimize} against pairwise absorption: the same terms in the same order. */
public class TestMinimize {
    static List<BitSet> pairwise(List<BitSet> terms) {
        List<BitSet> sorted = new ArrayList<>(new LinkedHashSet<>(terms));
        sorted.sort(Comparator.comparingInt(BitSet::cardinality));
        List<BitSet> keep = new ArrayList<>();
        for (BitSet t : sorted) {
            boolean absorbed = false;
            for (BitSet k : keep) {
                BitSet c = (BitSet) k.clone();
                c.andNot(t);
                absorbed |= c.isEmpty();
            }
            if (!absorbed) {
                keep.add(t);
            }
        }
        return keep;
    }

    /** Random terms with duplicates, supersets, subsets that drop the lowest variable, and now and then the empty term. */
    @Test
    public void randomTerms() {
        Random rnd = new Random(7);
        for (int round = 0; round < 300; round++) {
            int variables = 2 + rnd.nextInt(40);
            List<BitSet> terms = new ArrayList<>();
            int n = rnd.nextInt(80);
            for (int i = 0; i < n; i++) {
                BitSet t = new BitSet();
                int size = 1 + rnd.nextInt(Math.min(6, variables));
                for (int j = 0; j < size; j++) {
                    t.set(rnd.nextInt(variables));
                }
                terms.add(t);
                if (rnd.nextInt(4) == 0) {
                    terms.add((BitSet) t.clone());
                }
                if (rnd.nextInt(3) == 0) {
                    BitSet s = (BitSet) t.clone();
                    s.set(rnd.nextInt(variables));
                    terms.add(s);
                }
                if (rnd.nextInt(5) == 0 && t.cardinality() > 1) {
                    BitSet s = (BitSet) t.clone();
                    s.clear(t.nextSetBit(0));
                    terms.add(s);
                }
            }
            if (round % 50 == 49) {
                terms.add(rnd.nextInt(2) == 0 ? 0 : terms.size(), new BitSet());
            }
            assertEquals(pairwise(terms), LineageDnf.minimize(terms), "round " + round);
        }
    }

    @Test
    public void emptyInput() {
        assertEquals(List.of(), LineageDnf.minimize(List.of()));
    }
}
