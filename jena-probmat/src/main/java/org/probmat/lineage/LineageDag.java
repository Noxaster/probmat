package org.probmat.lineage;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

import org.apache.jena.graph.Triple;

/**
 * The lineage of every recorded triple as a shared AND/OR DAG over the asserted triples.
 * <p>
 * The lineage of a triple is the least fixpoint of lin(t) = [t asserted] t or the disjunction,
 * over the recorded derivations of t, of the conjunction of the lineages of the body triples.
 * The builder processes the strongly connected components of the head-to-body graph in reverse
 * topological order. A component whose internal derivations all have a single body triple, such as
 * the pair of triples of a symmetric property, has one lineage for all its members: the disjunction
 * of its entries from outside. A component with an internal derivation of several body triples is
 * unrolled: layer k gives every member the disjunction of its entries and of its internal derivations
 * over the layer k - 1 nodes of the members in their bodies. A derivation of minimal height never
 * repeats a member on a path, so layer |members| is the least fixpoint (Deutch, Milo, Roy and Tannen,
 * Circuits for Datalog Provenance, ICDT 2014), and the unrolling stops earlier when a layer repeats the
 * previous one. A derived triple without recorded derivations, because its relation is outside the
 * {@link LineageScope}, becomes a reference.
 * <p>
 * Children always have smaller node ids than their parents.
 */
public final class LineageDag {
    public static final int LEAF = 0;
    public static final int REF = 1;
    public static final int AND = 2;
    public static final int OR = 3;

    private final IntArray kinds = new IntArray(64);
    private final IntArray triples = new IntArray(64);
    private final List<int[]> children = new ArrayList<>();
    private final Map<Key, Integer> shared = new HashMap<>();
    private final TripleDictionary dictionary;
    private final int[] root;

    private LineageDag(TripleDictionary dictionary) {
        this.dictionary = dictionary;
        this.root = new int[dictionary.size()];
        Arrays.fill(root, -1);
    }

    /**
     * Build the DAG from a frozen recorder.
     * @param asserted true for the triples of the base graph
     */
    public static LineageDag build(LineageRecorder recorder, Predicate<Triple> asserted) {
        LineageDag dag = new LineageDag(recorder.dictionary());
        dag.construct(recorder.log(), asserted);
        return dag;
    }

    private void construct(DerivationLog log, Predicate<Triple> asserted) {
        int n = dictionary.size();
        int[] comp = new int[n];
        List<int[]> comps = components(log, n, comp);
        for (int c = 0; c < comps.size(); c++) {
            int[] members = comps.get(c);
            if (members.length > 1 && hasMultiBodyCycle(log, members, comp, c)) {
                unroll(log, members, comp, c, asserted);
                continue;
            }
            List<Integer> entries = new ArrayList<>();
            for (int t : members) {
                entries.addAll(entries(log, t, comp, c, asserted));
            }
            if (entries.isEmpty()) {
                for (int t : members) {
                    root[t] = leaf(REF, t);
                }
                continue;
            }
            int node = gate(OR, entries.stream().mapToInt(Integer::intValue).toArray());
            for (int t : members) {
                root[t] = node;
            }
        }
    }

    /** True if some derivation of a member has several body triples, one of them in the member's component. */
    private static boolean hasMultiBodyCycle(DerivationLog log, int[] members, int[] comp, int c) {
        for (int t : members) {
            for (int k = 0; k < log.derivationCount(t); k++) {
                int pos = log.derivation(t, k);
                int len = log.bodyLengthAt(pos);
                if (len < 2) {
                    continue;
                }
                for (int i = 0; i < len; i++) {
                    if (comp[log.bodyAt(pos, i)] == c) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    /** The leaf of an asserted triple and the AND nodes of its derivations whose bodies lie outside component c. */
    private List<Integer> entries(DerivationLog log, int t, int[] comp, int c, Predicate<Triple> asserted) {
        List<Integer> out = new ArrayList<>();
        if (asserted.test(dictionary.triple(t))) {
            out.add(leaf(LEAF, t));
        }
        for (int k = 0; k < log.derivationCount(t); k++) {
            int pos = log.derivation(t, k);
            int len = log.bodyLengthAt(pos);
            int[] body = new int[len];
            boolean outside = true;
            for (int i = 0; i < len; i++) {
                int b = log.bodyAt(pos, i);
                if (comp[b] == c) {
                    outside = false;
                    break;
                }
                body[i] = root[b];
            }
            if (outside) {
                out.add(gate(AND, body));
            }
        }
        return out;
    }

    /**
     * The least fixpoint on a component with an internal derivation of several body triples. Layer k gives every
     * member the disjunction of its entries and of its internal derivations over the layer k - 1 nodes of the members
     * in their bodies, and a member without such a disjunct is false in that layer. Layer |members| is the fixpoint,
     * and a member that is still false there becomes a reference.
     */
    private void unroll(DerivationLog log, int[] members, int[] comp, int c, Predicate<Triple> asserted) {
        int m = members.length;
        Map<Integer, Integer> slot = new HashMap<>();
        for (int i = 0; i < m; i++) {
            slot.put(members[i], i);
        }
        List<List<Integer>> base = new ArrayList<>(m);
        List<List<Integer>> internal = new ArrayList<>(m);
        for (int i = 0; i < m; i++) {
            int t = members[i];
            base.add(entries(log, t, comp, c, asserted));
            List<Integer> inside = new ArrayList<>();
            for (int k = 0; k < log.derivationCount(t); k++) {
                int pos = log.derivation(t, k);
                for (int j = 0; j < log.bodyLengthAt(pos); j++) {
                    if (comp[log.bodyAt(pos, j)] == c) {
                        inside.add(pos);
                        break;
                    }
                }
            }
            internal.add(inside);
        }
        int[] layer = new int[m];
        Arrays.fill(layer, -1);
        for (int round = 1; round <= m; round++) {
            int[] next = new int[m];
            boolean changed = false;
            for (int i = 0; i < m; i++) {
                List<Integer> kids = new ArrayList<>(base.get(i));
                for (int pos : internal.get(i)) {
                    int len = log.bodyLengthAt(pos);
                    int[] body = new int[len];
                    boolean present = true;
                    for (int j = 0; j < len && present; j++) {
                        int b = log.bodyAt(pos, j);
                        body[j] = comp[b] == c ? layer[slot.get(b)] : root[b];
                        present = body[j] >= 0;
                    }
                    if (present) {
                        kids.add(gate(AND, body));
                    }
                }
                next[i] = kids.isEmpty() ? -1 : gate(OR, kids.stream().mapToInt(Integer::intValue).toArray());
                changed |= next[i] != layer[i];
            }
            layer = next;
            if (!changed) {
                break;
            }
        }
        for (int i = 0; i < m; i++) {
            root[members[i]] = layer[i] >= 0 ? layer[i] : leaf(REF, members[i]);
        }
    }

    /**
     * Iterative Tarjan on the head-to-body graph. Components come out in reverse topological order,
     * so the bodies of a component's external derivations belong to earlier components.
     */
    private static List<int[]> components(DerivationLog log, int n, int[] comp) {
        int[] index = new int[n];
        int[] low = new int[n];
        boolean[] onStack = new boolean[n];
        Arrays.fill(index, -1);
        int[] stack = new int[n];
        int sp = 0;
        int[] workNode = new int[n];
        int[] workDeriv = new int[n];
        int[] workBody = new int[n];
        int counter = 0;
        List<int[]> out = new ArrayList<>();
        for (int start = 0; start < n; start++) {
            if (index[start] >= 0) {
                continue;
            }
            int wp = 0;
            workNode[wp] = start;
            workDeriv[wp] = 0;
            workBody[wp] = 0;
            wp++;
            index[start] = low[start] = counter++;
            stack[sp++] = start;
            onStack[start] = true;
            while (wp > 0) {
                int v = workNode[wp - 1];
                int next = -1;
                while (workDeriv[wp - 1] < log.derivationCount(v)) {
                    int pos = log.derivation(v, workDeriv[wp - 1]);
                    if (workBody[wp - 1] < log.bodyLengthAt(pos)) {
                        int w = log.bodyAt(pos, workBody[wp - 1]++);
                        if (index[w] < 0) {
                            next = w;
                            break;
                        } else if (onStack[w]) {
                            low[v] = Math.min(low[v], index[w]);
                        }
                    } else {
                        workDeriv[wp - 1]++;
                        workBody[wp - 1] = 0;
                    }
                }
                if (next >= 0) {
                    index[next] = low[next] = counter++;
                    stack[sp++] = next;
                    onStack[next] = true;
                    workNode[wp] = next;
                    workDeriv[wp] = 0;
                    workBody[wp] = 0;
                    wp++;
                    continue;
                }
                wp--;
                if (wp > 0) {
                    int u = workNode[wp - 1];
                    low[u] = Math.min(low[u], low[v]);
                }
                if (low[v] == index[v]) {
                    int size = 0;
                    int top = sp;
                    do {
                        size++;
                    } while (stack[--top] != v);
                    int[] members = new int[size];
                    for (int i = 0; i < size; i++) {
                        int w = stack[--sp];
                        onStack[w] = false;
                        comp[w] = out.size();
                        members[i] = w;
                    }
                    out.add(members);
                }
            }
        }
        return out;
    }

    private int leaf(int kind, int triple) {
        return intern(kind, triple, null);
    }

    private int gate(int kind, int[] kids) {
        int[] sorted = Arrays.stream(kids).distinct().sorted().toArray();
        if (sorted.length == 1) {
            return sorted[0];
        }
        return intern(kind, -1, sorted);
    }

    private int intern(int kind, int triple, int[] kids) {
        Key key = new Key(kind, triple, kids);
        Integer id = shared.get(key);
        if (id != null) {
            return id;
        }
        int fresh = kinds.size();
        kinds.add(kind);
        triples.add(triple);
        children.add(kids == null ? new int[0] : kids);
        shared.put(key, fresh);
        return fresh;
    }

    /** The lineage node of a triple, or -1 if the recorder never saw the triple. */
    public int root(Triple t) {
        int id = dictionary.lookup(t);
        return id < 0 ? -1 : root[id];
    }

    public int size() {
        return kinds.size();
    }

    public int kind(int node) {
        return kinds.get(node);
    }

    public int[] children(int node) {
        return children.get(node);
    }

    /** The triple of a {@link #LEAF} or {@link #REF} node. */
    public Triple triple(int node) {
        return dictionary.triple(triples.get(node));
    }

    /**
     * Evaluate a node in one world. The predicate gives the truth of every leaf and reference.
     * Children precede parents, so one pass over the node ids suffices.
     */
    public boolean eval(int node, Predicate<Triple> world) {
        boolean[] value = new boolean[node + 1];
        for (int v = 0; v <= node; v++) {
            int k = kinds.get(v);
            if (k == LEAF || k == REF) {
                value[v] = world.test(triple(v));
            } else if (k == AND) {
                boolean b = true;
                for (int c : children.get(v)) {
                    b &= value[c];
                }
                value[v] = b;
            } else {
                boolean b = false;
                for (int c : children.get(v)) {
                    b |= value[c];
                }
                value[v] = b;
            }
        }
        return value[node];
    }

    /** The triples of the {@link #LEAF} nodes below a node. */
    public Set<Triple> leaves(int node) {
        return collect(node, LEAF);
    }

    /** The triples of the {@link #REF} nodes below a node. */
    public Set<Triple> references(int node) {
        return collect(node, REF);
    }

    private Set<Triple> collect(int node, int kind) {
        Set<Triple> out = new LinkedHashSet<>();
        boolean[] seen = new boolean[node + 1];
        int[] stack = new int[node + 1];
        int sp = 0;
        stack[sp++] = node;
        seen[node] = true;
        while (sp > 0) {
            int v = stack[--sp];
            if (kinds.get(v) == kind) {
                out.add(triple(v));
            }
            for (int c : children.get(v)) {
                if (!seen[c]) {
                    seen[c] = true;
                    stack[sp++] = c;
                }
            }
        }
        return out;
    }

    private record Key(int kind, int triple, int[] kids) {
        @Override
        public boolean equals(Object o) {
            return o instanceof Key k && k.kind == kind && k.triple == triple && Arrays.equals(k.kids, kids);
        }

        @Override
        public int hashCode() {
            return 31 * (31 * kind + triple) + Arrays.hashCode(kids);
        }
    }
}
