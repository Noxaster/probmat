package org.probmat.closure;

import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.PrimitiveIterator;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;

/**
 * The closure of one transitive property P over integer node ids.
 * <ul>
 * <li>A symmetric property, one with the rule (?x P ?y) -> (?y P ?x), keeps union-find components of its edges. Its
 * closure is C x C for every component C, (x, x) included.</li>
 * <li>Any other transitive property keeps adjacency lists. Its closure is reachability by paths of length at least
 * one, so (x, x) belongs to it exactly when x lies on a cycle.</li>
 * </ul>
 * The edges are the P triples of the RETE graph. A fed closure computes the pairs that RETE does not have yet, after
 * each round only for the components or properties that gained an edge, and hands them to RETE. A view closure, for a
 * property that no other rule reads, keeps its pairs here; {@link ClosureGraph} exposes them as triples.
 */
final class Closure {
    final Node p;
    final boolean symmetric;
    final boolean view;
    private final Map<Node, Integer> ids = new HashMap<>();
    private final List<Node> nodes = new ArrayList<>();
    /** The codes of the P triples in the RETE graph: edges, and for a fed closure the pairs it added. */
    final LongSet present = new LongSet();
    /** The codes of the pairs that a fed closure added to RETE. */
    final LongSet added = new LongSet();

    private int[] parent = new int[16];
    private int[] rank = new int[16];
    private int[][] succ = new int[16][];
    private int[] succLen = new int[16];
    private final List<Integer> touched = new ArrayList<>();
    private boolean dirty;

    private boolean finished;
    private int[] comp;
    private int[][] members;
    private int[][] reach;
    private long extra;

    Closure(Node p, boolean symmetric, boolean view) {
        this.p = p;
        this.symmetric = symmetric;
        this.view = view;
    }

    private int id(Node n) {
        Integer i = ids.get(n);
        if (i != null) {
            return i;
        }
        int k = nodes.size();
        ids.put(n, k);
        nodes.add(n);
        if (k == parent.length) {
            int m = k * 2;
            parent = Arrays.copyOf(parent, m);
            rank = Arrays.copyOf(rank, m);
            succ = Arrays.copyOf(succ, m);
            succLen = Arrays.copyOf(succLen, m);
        }
        parent[k] = k;
        return k;
    }

    private int find(int x) {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }

    private void union(int a, int b) {
        int ra = find(a);
        int rb = find(b);
        if (ra == rb) {
            return;
        }
        if (rank[ra] < rank[rb]) {
            parent[ra] = rb;
        } else if (rank[ra] > rank[rb]) {
            parent[rb] = ra;
        } else {
            parent[rb] = ra;
            rank[ra]++;
        }
    }

    /** Registers a P triple of the RETE graph. */
    void addEdge(Triple t) {
        int u = id(t.getSubject());
        int v = id(t.getObject());
        if (!present.add(LongSet.code(u, v))) {
            return;
        }
        if (symmetric) {
            union(u, v);
            touched.add(u);
        } else {
            if (succ[u] == null) {
                succ[u] = new int[2];
            } else if (succLen[u] == succ[u].length) {
                succ[u] = Arrays.copyOf(succ[u], succLen[u] * 2);
            }
            succ[u][succLen[u]++] = v;
        }
        dirty = true;
    }

    /**
     * For a fed closure, appends to out the closure pairs that RETE does not have, and records them as present and
     * added. A symmetric closure revisits only the components that gained an edge since the last call.
     */
    void newPairs(List<Triple> out) {
        if (view || !dirty) {
            return;
        }
        dirty = false;
        int n = nodes.size();
        if (symmetric) {
            Set<Integer> roots = new java.util.HashSet<>();
            for (int x : touched) {
                roots.add(find(x));
            }
            touched.clear();
            Map<Integer, List<Integer>> byRoot = new HashMap<>();
            for (int x = 0; x < n; x++) {
                int r = find(x);
                if (roots.contains(r)) {
                    byRoot.computeIfAbsent(r, k -> new ArrayList<>()).add(x);
                }
            }
            for (List<Integer> c : byRoot.values()) {
                for (int x : c) {
                    for (int y : c) {
                        emit(x, y, out);
                    }
                }
            }
            return;
        }
        int[] stamp = new int[n];
        Arrays.fill(stamp, -1);
        int[] queue = new int[n];
        for (int u = 0; u < n; u++) {
            int tail = bfs(u, stamp, queue);
            for (int i = 0; i < tail; i++) {
                emit(u, queue[i], out);
            }
        }
    }

    private void emit(int u, int v, List<Triple> out) {
        long c = LongSet.code(u, v);
        if (!present.contains(c)) {
            present.add(c);
            added.add(c);
            out.add(Triple.create(nodes.get(u), p, nodes.get(v)));
        }
    }

    /** The nodes reachable from u by a path of length at least one, into queue; returns their number. */
    private int bfs(int u, int[] stamp, int[] queue) {
        int head = 0;
        int tail = 0;
        for (int i = 0; i < succLen[u]; i++) {
            int v = succ[u][i];
            if (stamp[v] != u) {
                stamp[v] = u;
                queue[tail++] = v;
            }
        }
        while (head < tail) {
            int w = queue[head++];
            for (int i = 0; i < succLen[w]; i++) {
                int x = succ[w][i];
                if (stamp[x] != u) {
                    stamp[x] = u;
                    queue[tail++] = x;
                }
            }
        }
        return tail;
    }

    /** Builds the query structures of a view closure; called once the materialization has reached its fixpoint. */
    void finish() {
        finished = true;
        if (!view) {
            return;
        }
        int n = nodes.size();
        long total = 0;
        if (symmetric) {
            comp = new int[n];
            int[] count = new int[n];
            for (int x = 0; x < n; x++) {
                comp[x] = find(x);
                count[comp[x]]++;
            }
            members = new int[n][];
            int[] fill = new int[n];
            for (int x = 0; x < n; x++) {
                int r = comp[x];
                if (members[r] == null) {
                    members[r] = new int[count[r]];
                }
                members[r][fill[r]++] = x;
            }
            for (int r = 0; r < n; r++) {
                if (members[r] != null) {
                    total += (long) members[r].length * members[r].length;
                }
            }
        } else {
            reach = new int[n][];
            int[] stamp = new int[n];
            Arrays.fill(stamp, -1);
            int[] queue = new int[n];
            for (int u = 0; u < n; u++) {
                int tail = bfs(u, stamp, queue);
                reach[u] = Arrays.copyOf(queue, tail);
                Arrays.sort(reach[u]);
                total += tail;
            }
        }
        extra = total - present.size();
    }

    /** The number of closure pairs of a view closure that the RETE graph does not hold. */
    long extra() {
        return view && finished ? extra : 0;
    }

    private boolean inClosure(int u, int v) {
        return symmetric ? comp[u] == comp[v] : Arrays.binarySearch(reach[u], v) >= 0;
    }

    /**
     * Whether (s, P, o) is a pair that the closure contributes beyond the RETE graph: an added pair of a fed closure,
     * or a pair of a finished view closure that RETE does not hold. During the materialization a view closure
     * contributes nothing to RETE, so it reports no pair then.
     */
    boolean isExtraPair(Node s, Node o) {
        Integer u = ids.get(s);
        Integer v = ids.get(o);
        if (u == null || v == null) {
            return false;
        }
        long c = LongSet.code(u, v);
        if (!view) {
            return added.contains(c);
        }
        return finished && !present.contains(c) && inClosure(u, v);
    }

    /** The pairs that a finished view closure contributes beyond the RETE graph, matching s and o (null for any). */
    Iterator<Triple> extraPairs(Node s, Node o) {
        if (!view || !finished) {
            return Collections.emptyIterator();
        }
        if (s != null && o != null) {
            return isExtraPair(s, o) ? List.of(Triple.create(s, p, o)).iterator() : Collections.emptyIterator();
        }
        if (s != null) {
            Integer u = ids.get(s);
            if (u == null) {
                return Collections.emptyIterator();
            }
            return new Pairs(new int[] {u}, -1);
        }
        if (o != null) {
            Integer v = ids.get(o);
            if (v == null) {
                return Collections.emptyIterator();
            }
            return new Pairs(symmetric ? members[comp[v]] : null, v);
        }
        return new Pairs(null, -1);
    }

    /**
     * The extra pairs of the sources (all nodes if null) towards their closure targets, or towards target alone when
     * it is not negative, without the pairs that the RETE graph holds.
     */
    private final class Pairs implements Iterator<Triple> {
        private final int[] sources;
        private final int target;
        private int si = -1;
        private int[] targets = new int[0];
        private int ti;
        private Triple next;

        Pairs(int[] sources, int target) {
            this.sources = sources;
            this.target = target;
            advance();
        }

        private int sourceCount() {
            return sources == null ? nodes.size() : sources.length;
        }

        private void advance() {
            next = null;
            while (true) {
                if (target >= 0) {
                    while (++si < sourceCount()) {
                        int u = sources == null ? si : sources[si];
                        if (inClosure(u, target) && !present.contains(LongSet.code(u, target))) {
                            next = Triple.create(nodes.get(u), p, nodes.get(target));
                            return;
                        }
                    }
                    return;
                }
                while (ti < targets.length) {
                    int u = sources == null ? si : sources[si];
                    int v = targets[ti++];
                    if (!present.contains(LongSet.code(u, v))) {
                        next = Triple.create(nodes.get(u), p, nodes.get(v));
                        return;
                    }
                }
                if (++si >= sourceCount()) {
                    return;
                }
                int u = sources == null ? si : sources[si];
                targets = symmetric ? members[comp[u]] : reach[u];
                ti = 0;
            }
        }

        @Override
        public boolean hasNext() {
            return next != null;
        }

        @Override
        public Triple next() {
            if (next == null) {
                throw new NoSuchElementException();
            }
            Triple t = next;
            advance();
            return t;
        }
    }

    /** The pairs that the closure contributes beyond the RETE graph, as a set of triples. */
    Set<Triple> pairSet() {
        return new AbstractSet<>() {
            @Override
            public boolean contains(Object o) {
                return o instanceof Triple t && p.equals(t.getPredicate()) && isExtraPair(t.getSubject(), t.getObject());
            }

            @Override
            public int size() {
                return (int) Math.min(Integer.MAX_VALUE, view ? extra() : added.size());
            }

            @Override
            public Iterator<Triple> iterator() {
                if (view) {
                    return extraPairs(null, null);
                }
                PrimitiveIterator.OfLong it = added.iterator();
                return new Iterator<>() {
                    @Override
                    public boolean hasNext() {
                        return it.hasNext();
                    }

                    @Override
                    public Triple next() {
                        long c = it.nextLong();
                        return Triple.create(nodes.get(LongSet.first(c)), p, nodes.get(LongSet.second(c)));
                    }
                };
            }
        };
    }
}
