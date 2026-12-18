package org.probmat.closure;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.atomic.AtomicLong;

import org.probmat.prob.Estimate;
import org.probmat.prob.ExternalCounter;
import org.probmat.prob.NotComputed;

/**
 * Two-terminal reliability of a graph with independent edges, decomposed into cores.
 * <p>
 * Every simple path from s to t passes, in order, through the cut vertices that separate s from t,
 * and between two consecutive ones it stays inside one block (a biconnected component, found with
 * the Hopcroft-Tarjan algorithm on the underlying undirected graph). Blocks share no edges, so the
 * reliability is the product of the reliabilities of the blocks on the path of the block-cut tree.
 * Inside a block, parallel edges merge into an OR, a non-terminal vertex with one way in and one way
 * out merges its two edges into an AND, and edges that no simple path from entry to exit can use
 * are removed. What remains is the core of the block. The same holds for directed graphs, where a
 * series vertex has one incoming and one outgoing edge, and edges into the entry or out of the exit
 * are unusable.
 * <p>
 * The graph may also be mixed: every edge is either directed, usable from its first vertex to its second only, or
 * undirected, one edge with one probability that a path can use in either direction. An undirected edge is one edge
 * of the underlying graph, so the blocks are those of the same graph with orientations forgotten, and the argument
 * above holds unchanged: it only uses that a simple path cannot leave a block and come back. Inside a block that has
 * edges of both kinds, the reduction follows the ways in and out of a vertex w that is not a terminal: an undirected
 * edge at w is a way in and a way out, a directed edge one of the two. A simple path that visits w enters it by one
 * edge and leaves it by another, so
 * <ul>
 * <li>w without a way in or without a way out, or with a single edge, carries no simple path: its edges go;</li>
 * <li>w with two edges carries exactly the paths that enter by one and leave by the other: they merge into an AND,
 * undirected if both are undirected, otherwise directed from the end of the edge that can enter to the end of the
 * edge that can leave (if both are directed, they are one way in and one way out, by the first rule);</li>
 * <li>an undirected edge that is the only way in (or out) of w is used only in that direction, so it becomes a
 * directed edge; likewise an undirected edge at the entry is only left and one at the exit only entered;</li>
 * <li>parallel edges merge only with edges of the same kind and, if directed, the same direction.</li>
 * </ul>
 * Each step keeps whether the exit is reachable from the entry in every world, when a merged edge counts as present
 * exactly when the AND or the OR of the edges it replaces holds (its {@link Label}, whose probability the edge gets),
 * so it keeps the reliability. A block whose edges are all directed or all undirected is reduced exactly as in the
 * directed or undirected graph.
 * <p>
 * The rules above drop the edges at a vertex without a way in or out, which in a directed block without cycles leaves
 * exactly the edges on walks from the entry to the exit. A cycle keeps every vertex on it with a way in and out, so in
 * a block with cycles the rules alone keep cycles that no walk from the entry to the exit passes, and the edges that
 * lead to or away from them. Before the rules, a block with a directed edge therefore keeps only the edges of
 * {@link CoreReducer#onWalks}: an edge from u to v stays when u is reachable from the entry and the exit from v,
 * without passing the other terminal on the way. Every edge of a simple path from the entry to the exit passes that
 * test, so the reliability is unchanged.
 */
public final class TwoTerminal {

    /** A formula over the original edges: an edge, or the AND of a series or the OR of a parallel. */
    public record Label(int edge, boolean and, List<Label> children) {
        static Label leaf(int e) {
            return new Label(e, false, List.of());
        }

        public boolean isLeaf() {
            return children.isEmpty();
        }

        public double probability(double[] p) {
            if (isLeaf()) {
                return p[edge];
            }
            double r = and ? 1 : 0;
            for (Label c : children) {
                r = and ? r * c.probability(p) : org.probmat.prob.Probability.union(r, c.probability(p));
            }
            return r;
        }

        /** The original edges below this label; each appears once. */
        public void edges(List<Integer> out) {
            if (isLeaf()) {
                out.add(edge);
            } else {
                for (Label c : children) {
                    c.edges(out);
                }
            }
        }
    }

    /** An edge of a core from u to v, or between u and v when undirected, with its formula over the original edges. */
    public record Edge(int u, int v, Label label, boolean undirected) {}

    /** A block on the path from s to t, entered at entry and left at exit, with its reduced edges. */
    public record Block(int entry, int exit, List<Edge> core) {}

    /** Large blocks use the worklist reducer; exact limits apply to the resulting core. */
    public static final int MAX_BLOCK_EDGES = 200;

    /** Cores with more edges than this are not enumerated; the pairs whose path crosses them are not computed. */
    public static final int MAX_CORE_EDGES = 24;

    private final int n;
    private final int[][] edges;
    /** Per edge, whether it is undirected. */
    private final boolean[] undirected;
    /** No edge is undirected (also for an empty graph built as directed). */
    private final boolean directed;
    /** Some edges are directed and some undirected. */
    private final boolean mixed;
    private List<List<Integer>> blocks;
    private Map<Integer, List<Integer>> blocksOf;
    private int[] parent;
    private int[] depth;
    private int[] root;
    private final Map<Integer, Map<Integer, List<Integer>>> outgoingByBlock = new HashMap<>();
    private final Map<Long, Double> coreValue = new HashMap<>();
    private final Map<Long, String> coreTooLarge = new HashMap<>();
    private double[] coreP;

    /** The number of probable paths of the lower bound of {@link BlockBounds} ({@code -Dprobmat.boundPaths}). */
    public static final int BOUND_PATHS = Integer.getInteger("probmat.boundPaths", 8);
    /** The expansion steps of the path DNF of {@link BlockBounds} ({@code -Dprobmat.boundBudget}). */
    public static final long BOUND_BUDGET = Long.getLong("probmat.boundBudget", 1_000L);
    /** The threads of {@link #prepareEstimates} ({@code -Dprobmat.coreThreads}). */
    public static final int CORE_THREADS = Integer.getInteger("probmat.coreThreads", 4);

    private final Map<Long, Estimate> coreEstimate = new ConcurrentHashMap<>();
    /**
     * The blocks of an undirected graph whose first core exceeded the limits of the external counter, whose cores
     * differ only near the terminals; in a directed or mixed graph the cores (block, entry, exit), since the edges on
     * the walks between two terminals of a block can differ entirely (see {@link #tooSlowKey}).
     */
    private final Map<Long, Boolean> counterTooSlow = new ConcurrentHashMap<>();
    /** As {@link #counterTooSlow}, for the cores the factoring left as bounds. */
    private final Map<Long, Boolean> factoringTooSlow = new ConcurrentHashMap<>();
    private final AtomicLong coresEnumerated = new AtomicLong();
    private final AtomicLong coresExternal = new AtomicLong();
    private final AtomicLong coresFactored = new AtomicLong();
    private final AtomicLong coresBounded = new AtomicLong();
    private final AtomicLong coreNanos = new AtomicLong();
    private double[] estimateP;

    /** A graph whose edges are all directed, or all undirected. */
    public TwoTerminal(int vertices, int[][] edges, boolean directed) {
        this.n = vertices;
        this.edges = edges;
        this.undirected = uniform(edges.length, !directed);
        this.directed = directed;
        this.mixed = false;
    }

    /**
     * A graph with directed and undirected edges: edge e goes from edges[e][0] to edges[e][1], in both directions when
     * undirected[e]. With edges of one kind only, it is the directed or the undirected graph of the other constructor.
     */
    public TwoTerminal(int vertices, int[][] edges, boolean[] undirected) {
        if (undirected.length != edges.length) {
            throw new IllegalArgumentException(undirected.length + " flags for " + edges.length + " edges");
        }
        this.n = vertices;
        this.edges = edges;
        this.undirected = undirected.clone();
        boolean anyUndirected = false;
        boolean anyDirected = false;
        for (boolean u : undirected) {
            anyUndirected |= u;
            anyDirected |= !u;
        }
        this.directed = !anyUndirected;
        this.mixed = anyUndirected && anyDirected;
    }

    static boolean[] uniform(int m, boolean value) {
        boolean[] b = new boolean[m];
        Arrays.fill(b, value);
        return b;
    }

    /** Whether the graph has both directed and undirected edges. */
    public boolean mixed() {
        return mixed;
    }

    /** The blocks, the blocks of every vertex and the block-cut tree, computed once for all pairs. */
    private void prepare() {
        if (blocks != null) {
            return;
        }
        blocks = biconnectedComponents();
        blocksOf = new HashMap<>();
        for (int b = 0; b < blocks.size(); b++) {
            Set<Integer> vs = new HashSet<>();
            if (directed && blocks.get(b).size() > MAX_BLOCK_EDGES) {
                var bySource = new HashMap<Integer, List<Integer>>();
                List<Integer> block = blocks.get(b);
                for (int i = 0; i < block.size(); i++) {
                    bySource.computeIfAbsent(edges[block.get(i)][0], k -> new ArrayList<>()).add(i);
                }
                outgoingByBlock.put(b, bySource);
            }
            for (int e : blocks.get(b)) {
                vs.add(edges[e][0]);
                vs.add(edges[e][1]);
            }
            for (int v : vs) {
                blocksOf.computeIfAbsent(v, k -> new ArrayList<>()).add(b);
            }
        }
        Map<Integer, List<Integer>> tree = new HashMap<>();
        for (Map.Entry<Integer, List<Integer>> e : blocksOf.entrySet()) {
            if (e.getValue().size() > 1) {
                int cut = blocks.size() + e.getKey();
                for (int b : e.getValue()) {
                    tree.computeIfAbsent(cut, k -> new ArrayList<>()).add(b);
                    tree.computeIfAbsent(b, k -> new ArrayList<>()).add(cut);
                }
            }
        }
        // One rooted forest for all sources. Each cut node is adjacent to a block.
        int size = blocks.size() + n;
        parent = new int[size];
        depth = new int[size];
        root = new int[size];
        Arrays.fill(root, -1);
        Deque<Integer> queue = new ArrayDeque<>();
        for (int b = 0; b < blocks.size(); b++) {
            if (root[b] != -1) continue;
            root[b] = b;
            parent[b] = -1;
            queue.add(b);
            while (!queue.isEmpty()) {
                int u = queue.remove();
                for (int w : tree.getOrDefault(u, List.of())) {
                    if (root[w] != -1) continue;
                    parent[w] = u;
                    depth[w] = depth[u] + 1;
                    root[w] = b;
                    queue.add(w);
                }
            }
        }
    }

    private int treeNode(int v) {
        List<Integer> bs = blocksOf.get(v);
        return bs.size() > 1 ? blocks.size() + v : bs.get(0);
    }

    /** Unique path in source-to-target order, or empty across components. Cost is linear in path length. */
    private List<Integer> blockPath(int start, int goal) {
        if (root[start] != root[goal]) return List.of();
        if (start == goal) return List.of(start);
        List<Integer> path = new ArrayList<>();
        List<Integer> suffix = new ArrayList<>();
        while (start != goal) {
            if (depth[start] >= depth[goal]) {
                path.add(start);
                start = parent[start];
            } else {
                suffix.add(goal);
                goal = parent[goal];
            }
        }
        path.add(start);
        for (int i = suffix.size() - 1; i >= 0; i--) path.add(suffix.get(i));
        return path;
    }

    /**
     * Reliability from s to t as {@link #reliability}, with the block-cut forest indexed once and the
     * reliability of every core cached per block, entry and exit, so that all pairs whose paths
     * cross a block share its core. Undirected pairs share the entry in both directions. Throws
     * {@link org.probmat.prob.NotComputed} when a reduced core has more than {@link #MAX_CORE_EDGES} edges.
     */
    public double reliabilityCached(int s, int t, double[] p) {
        if (s == t) {
            throw new IllegalArgumentException("s and t must differ");
        }
        prepare();
        if (p != coreP) {
            coreValue.clear();
            coreTooLarge.clear();
            coreP = p;
        }
        if (!blocksOf.containsKey(s) || !blocksOf.containsKey(t)) {
            return 0;
        }
        List<Integer> path = blockPath(treeNode(s), treeNode(t));
        if (path.isEmpty()) return 0;
        double r = 1;
        int current = s;
        for (int i = 0; i < path.size(); i++) {
            int node = path.get(i);
            if (node >= blocks.size()) {
                continue;
            }
            int exit = t;
            for (int j = i + 1; j < path.size(); j++) {
                if (path.get(j) >= blocks.size()) {
                    exit = path.get(j) - blocks.size();
                    break;
                }
            }
            r *= coreValue(node, current, exit, p);
            current = exit;
        }
        return r;
    }

    /**
     * Only tails reachable from entry without continuing past exit can occur on a terminal walk.
     * Keep their arcs in the original order. CoreReducer still tests both directions of reachability
     * and sees every eligible walk, including cycles. Other kinds of block use the full edge list.
     */
    private List<Integer> candidates(int block, int entry, int exit) {
        List<Integer> all = blocks.get(block);
        Map<Integer, List<Integer>> index = outgoingByBlock.get(block);
        if (index == null || entry == exit) return all;
        List<Integer> positions = new ArrayList<>();
        Set<Integer> seen = new HashSet<>();
        Deque<Integer> todo = new ArrayDeque<>();
        seen.add(entry);
        todo.add(entry);
        while (!todo.isEmpty()) {
            int u = todo.remove();
            for (int i : index.getOrDefault(u, List.of())) {
                positions.add(i);
                int v = edges[all.get(i)][1];
                if (v != exit && seen.add(v)) todo.add(v);
            }
        }
        positions.sort(null);
        positions.replaceAll(all::get);
        return positions;
    }

    private double coreValue(int block, int entry, int exit, double[] p) {
        long key = estimateKey(block, entry, exit);
        Double v = coreValue.get(key);
        if (v != null) {
            return v;
        }
        String why = coreTooLarge.get(key);
        if (why == null) {
            List<Integer> be = candidates(block, entry, exit);
            if (blocks.get(block).size() > MAX_BLOCK_EDGES) {
                int[][] es = new int[be.size()][];
                double[] q = new double[be.size()];
                boolean[] und = new boolean[be.size()];
                for (int i = 0; i < be.size(); i++) {
                    int e = be.get(i);
                    es[i] = edges[e];
                    q[i] = p[e];
                    und[i] = undirected[e];
                }
                CoreReducer.Core core = CoreReducer.reduce(es, q, und, entry, exit);
                if (core.edges().length > MAX_CORE_EDGES) {
                    why = "a reduced core of " + core.edges().length + " edges, above " + MAX_CORE_EDGES;
                } else {
                    double value = enumerate(n, core.edges(), core.undirected(), entry, exit, core.q());
                    coreValue.put(key, value);
                    return value;
                }
            } else {
                List<Edge> core = reduce(be, entry, exit);
                if (core.size() > MAX_CORE_EDGES) {
                    why = "a core of " + core.size() + " edges, above " + MAX_CORE_EDGES;
                } else {
                    double value = coreReliability(new Block(entry, exit, core), p);
                    coreValue.put(key, value);
                    return value;
                }
            }
            coreTooLarge.put(key, why);
        }
        throw new org.probmat.prob.NotComputed("closure pair crosses " + why + " (needs the core back end)");
    }

    /**
     * An estimate of the reliability from s to t that also covers the pairs {@link #reliabilityCached} does not. The
     * cores it enumerates give the same values. Every other core is reduced by {@link CoreReducer}, also in blocks
     * above {@link #MAX_BLOCK_EDGES}; a core of at most {@link #MAX_CORE_EDGES} edges is enumerated, a larger one goes
     * to the external counter, and when the counter is unavailable, out of budget or too slow for the block, to
     * {@link FactoringReliability}, which gives an epsilon-approximation or bounds that meet those of
     * {@link BlockBounds}. Each estimate is cached per block, entry and exit, and the
     * estimates of the blocks on the path multiply, since the blocks share no edges.
     */
    public Estimate reliabilityEstimate(int s, int t, double[] p) {
        if (s == t) {
            throw new IllegalArgumentException("s and t must differ");
        }
        prepare();
        if (p != coreP) {
            coreValue.clear();
            coreTooLarge.clear();
            coreP = p;
        }
        if (p != estimateP) {
            coreEstimate.clear();
            counterTooSlow.clear();
            factoringTooSlow.clear();
            estimateP = p;
        }
        if (!blocksOf.containsKey(s) || !blocksOf.containsKey(t)) {
            return Estimate.exact(0.0);
        }
        List<Integer> path = blockPath(treeNode(s), treeNode(t));
        if (path.isEmpty()) return Estimate.exact(0.0);
        Estimate r = Estimate.exact(1.0);
        int current = s;
        for (int i = 0; i < path.size(); i++) {
            int node = path.get(i);
            if (node >= blocks.size()) {
                continue;
            }
            int exit = t;
            for (int j = i + 1; j < path.size(); j++) {
                if (path.get(j) >= blocks.size()) {
                    exit = path.get(j) - blocks.size();
                    break;
                }
            }
            r = r.times(coreEstimate(node, current, exit, p));
            current = exit;
        }
        if (r.isExact()) {
            return r;
        }
        // Reduced edge and exact block point values are rounded: widen the product by the slack of the factoring,
        // and keep the bounds on the original edges where they are tighter.
        double lo = Math.max(0.0, r.lower() - FactoringReliability.SLACK);
        double hi = Math.min(1.0, r.upper() + FactoringReliability.SLACK);
        Estimate widened = r.method() == Estimate.Method.BOUNDS ? Estimate.bounds(lo, hi) : Estimate.approx(lo, hi);
        return widened.hasValue() ? widened
                : meet(widened, new BlockBounds(edges, undirected, p).bounds(s, t, BOUND_PATHS, BOUND_BUDGET));
    }

    /** As {@link #selfReliabilityCached}, as an estimate. */
    public Estimate selfReliabilityEstimate(int x, double[] p) {
        if (mixed) {
            double any = undirectedAt(x, p);
            if (any >= 1.0) {
                return Estimate.exact(1.0);
            }
            Estimate r = splitWithoutUndirectedAt(x).reliabilityEstimate(x, n, p);
            if (!r.isExact()) {
                double lower = 0;
                double upper = 0;
                for (int i = 0; i < edges.length; i++) {
                    if (undirected[i] && (edges[i][0] == x || edges[i][1] == x)) {
                        lower = org.probmat.prob.Probability.unionLower(lower, p[i]);
                        upper = org.probmat.prob.Probability.unionUpper(upper, p[i]);
                    }
                }
                double lo = org.probmat.prob.Probability.unionLower(lower, r.lower());
                double hi = org.probmat.prob.Probability.unionUpper(upper, r.upper());
                return r.method() == Estimate.Method.BOUNDS ? Estimate.bounds(lo, hi) : Estimate.approx(lo, hi);
            }
            double v = org.probmat.prob.Probability.union(any, r.lower());
            return r.method() == Estimate.Method.EXTERNAL ? Estimate.external(v) : Estimate.exact(v);
        }
        if (!directed) {
            return Estimate.exact(selfReliability(x, p));
        }
        int[][] split = new int[edges.length][];
        for (int e = 0; e < edges.length; e++) {
            split[e] = new int[] {edges[e][0], edges[e][1] == x ? n : edges[e][1]};
        }
        return new TwoTerminal(n + 1, split, true).reliabilityEstimate(x, n, p);
    }

    /**
     * Computes the estimates of all pairs of vertices of every undirected block above {@link #MAX_BLOCK_EDGES} edges
     * on {@link #CORE_THREADS} threads, so that the later calls of {@link #reliabilityEstimate} find them cached. The
     * pairs of the first vertex of each block run alone, so that a block too hard for the external counter is known
     * before the other pairs try it. Only a graph whose edges are all undirected is prepared: there the estimate of a
     * pair serves both orders of its vertices.
     */
    public void prepareEstimates(double[] p) {
        prepare();
        if (directed || mixed) {
            return;
        }
        if (p != estimateP) {
            coreEstimate.clear();
            counterTooSlow.clear();
            factoringTooSlow.clear();
            estimateP = p;
        }
        ExecutorService pool = Executors.newFixedThreadPool(CORE_THREADS);
        try {
            for (int b = 0; b < blocks.size(); b++) {
                if (blocks.get(b).size() <= MAX_BLOCK_EDGES) {
                    continue;
                }
                List<Integer> vs = new ArrayList<>(blockVertices(b));
                final int block = b;
                List<Future<?>> jobs = new ArrayList<>();
                for (int i = 0; i < vs.size(); i++) {
                    final int u = vs.get(i);
                    Runnable job = () -> {
                        for (int j = 0; j < vs.size(); j++) {
                            int v = vs.get(j);
                            long key = estimateKey(block, u, v);
                            if (u < v && !coreEstimate.containsKey(key)) {
                                coreEstimate.put(key, computeCoreEstimate(block, u, v, p));
                            }
                        }
                    };
                    if (i == 0) {
                        job.run();
                    } else {
                        jobs.add(pool.submit(job));
                    }
                }
                for (Future<?> f : jobs) {
                    f.get();
                }
            }
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        } catch (ExecutionException e) {
            throw new IllegalStateException(e.getCause());
        } finally {
            pool.shutdown();
        }
    }

    /**
     * Counts of the cores estimated beyond the enumeration, by method, and the seconds spent on them. The two counts
     * "too slow" are of blocks in an undirected graph and of cores in a directed or mixed one ({@link #tooSlowKey}).
     */
    public Map<String, Number> estimateProfile() {
        Map<String, Number> m = new LinkedHashMap<>();
        m.put("cores_enumerated", coresEnumerated.get());
        m.put("cores_external", coresExternal.get());
        m.put("cores_factored", coresFactored.get());
        m.put("cores_bounded", coresBounded.get());
        m.put("blocks_too_slow_for_counter", counterTooSlow.size());
        m.put("blocks_too_slow_for_factoring", factoringTooSlow.size());
        m.put("core_seconds", coreNanos.get() / 1e9);
        return m;
    }

    private Set<Integer> blockVertices(int block) {
        Set<Integer> vs = new TreeSet<>();
        for (int e : blocks.get(block)) {
            vs.add(edges[e][0]);
            vs.add(edges[e][1]);
        }
        return vs;
    }

    private long estimateKey(int block, int entry, int exit) {
        if (!directed && !mixed && entry > exit) {
            int x = entry;
            entry = exit;
            exit = x;
        }
        return ((long) block * (n + 1L) + entry) * (n + 1L) + exit;
    }

    /**
     * The key under which a core too hard for the counter or the factoring is remembered: its block in an undirected
     * graph, whose remaining pairs then skip that method, and the core itself in a directed or mixed graph. The
     * estimates are cached per core, so there every core gets one try, within the budgets of the two methods.
     */
    private long tooSlowKey(int block, int entry, int exit) {
        return directed || mixed ? estimateKey(block, entry, exit) : block;
    }

    /** The edges of a block that a walk from a to b can use, by {@link CoreReducer#onWalks}. */
    private List<Integer> onWalks(List<Integer> blockEdges, int a, int b) {
        int[][] es = new int[blockEdges.size()][];
        boolean[] und = new boolean[blockEdges.size()];
        for (int i = 0; i < es.length; i++) {
            es[i] = edges[blockEdges.get(i)];
            und[i] = undirected[blockEdges.get(i)];
        }
        int[] keep = CoreReducer.onWalks(es, und, a, b);
        if (keep.length == es.length) {
            return blockEdges;
        }
        List<Integer> out = new ArrayList<>(keep.length);
        for (int i : keep) {
            out.add(blockEdges.get(i));
        }
        return out;
    }

    private Estimate coreEstimate(int block, int entry, int exit, double[] p) {
        if (blocks.get(block).size() <= MAX_BLOCK_EDGES) {
            try {
                return Estimate.exact(coreValue(block, entry, exit, p));
            } catch (NotComputed beyond) {
                // the core is beyond the enumeration
            }
        }
        long key = estimateKey(block, entry, exit);
        Estimate e = coreEstimate.get(key);
        if (e == null) {
            e = computeCoreEstimate(block, entry, exit, p);
            coreEstimate.put(key, e);
        }
        return e;
    }

    private Estimate computeCoreEstimate(int block, int entry, int exit, double[] p) {
        long t0 = System.nanoTime();
        long slow = tooSlowKey(block, entry, exit);
        try {
            List<Integer> be = onWalks(candidates(block, entry, exit), entry, exit);
            int[][] es = new int[be.size()][];
            double[] q = new double[be.size()];
            boolean[] und = new boolean[be.size()];
            for (int i = 0; i < be.size(); i++) {
                es[i] = edges[be.get(i)];
                q[i] = p[be.get(i)];
                und[i] = undirected[be.get(i)];
            }
            CoreReducer.Core core = mixed ? CoreReducer.reduce(es, q, und, entry, exit)
                    : CoreReducer.reduce(es, q, directed, entry, exit);
            if (core.edges().length <= MAX_CORE_EDGES) {
                coresEnumerated.incrementAndGet();
                Map<Integer, Integer> local = new HashMap<>(Map.of(entry, 0, exit, 1));
                int[][] les = new int[core.edges().length][];
                for (int i = 0; i < les.length; i++) {
                    les[i] = new int[] {local.computeIfAbsent(core.edges()[i][0], k -> local.size()),
                        local.computeIfAbsent(core.edges()[i][1], k -> local.size())};
                }
                return Estimate.exact(les.length == 0 ? 0.0
                        : enumerate(local.size(), les, core.undirected(), 0, 1, core.q()));
            }
            if (!counterTooSlow.containsKey(slow) && ExternalCounter.withinBudget()) {
                OptionalDouble r = CoreReliability.external(core.edges(), core.undirected(), entry, exit, core.q(),
                        ExternalCounter.callSeconds());
                if (r.isPresent()) {
                    coresExternal.incrementAndGet();
                    return Estimate.external(r.getAsDouble());
                }
                if (ExternalCounter.available()) {
                    counterTooSlow.put(slow, true);
                }
            }
            Estimate blockBounds = new BlockBounds(es, und, q).bounds(entry, exit, BOUND_PATHS, BOUND_BUDGET);
            if (blockBounds.isExact()) {
                return blockBounds;
            }
            if (!factoringTooSlow.containsKey(slow) && FactoringReliability.withinBudget()) {
                Estimate f = FactoringReliability.estimate(core.edges(), core.undirected(), core.q(), entry, exit,
                        BOUND_PATHS, BOUND_BUDGET);
                if (f.hasValue()) {
                    coresFactored.incrementAndGet();
                    return f;
                }
                factoringTooSlow.put(slow, true);
                coresBounded.incrementAndGet();
                return meet(f, blockBounds);
            }
            coresBounded.incrementAndGet();
            return blockBounds;
        } finally {
            coreNanos.addAndGet(System.nanoTime() - t0);
        }
    }

    /** The intersection of two sound intervals on one reliability; the second when rounding makes them disjoint. */
    private static Estimate meet(Estimate a, Estimate b) {
        double lo = Math.max(a.lower(), b.lower());
        double hi = Math.min(a.upper(), b.upper());
        return lo > hi ? b : Estimate.approx(lo, hi);
    }

    /**
     * The largest number of edges of a block that a path from s to t can use: the blocks on the tree path, or the
     * blocks at s when s = t; 0 when no path exists. A cheap structural test before any enumeration of paths.
     */
    public int largestBlockOnPath(int s, int t) {
        prepare();
        if (!blocksOf.containsKey(s) || !blocksOf.containsKey(t)) {
            return 0;
        }
        int largest = 0;
        if (s == t) {
            for (int b : blocksOf.get(s)) {
                largest = Math.max(largest, blocks.get(b).size());
            }
            return largest;
        }
        for (int x : blockPath(treeNode(s), treeNode(t))) {
            if (x < blocks.size()) {
                largest = Math.max(largest, blocks.get(x).size());
            }
        }
        return largest;
    }

    /** Original edges in the blocks on an undirected simple path between distinct terminals. */
    public java.util.BitSet edgesOnPath(int s, int t) {
        if (directed || mixed || s == t) throw new IllegalArgumentException("Distinct undirected terminals required");
        prepare();
        java.util.BitSet selected = new java.util.BitSet(edges.length);
        if (!blocksOf.containsKey(s) || !blocksOf.containsKey(t)) return selected;
        for (int x : blockPath(treeNode(s), treeNode(t))) {
            if (x < blocks.size()) for (int edge : blocks.get(x)) selected.set(edge);
        }
        return selected;
    }

    /** As {@link #selfReliability}, with the cached evaluation and its size limits for a directed or mixed graph. */
    public double selfReliabilityCached(int x, double[] p) {
        if (mixed) {
            double any = undirectedAt(x, p);
            return any >= 1.0 ? 1.0
                    : org.probmat.prob.Probability.union(any,
                            splitWithoutUndirectedAt(x).reliabilityCached(x, n, p));
        }
        if (!directed) {
            return selfReliability(x, p);
        }
        int[][] split = new int[edges.length][];
        for (int e = 0; e < edges.length; e++) {
            split[e] = new int[] {edges[e][0], edges[e][1] == x ? n : edges[e][1]};
        }
        return new TwoTerminal(n + 1, split, true).reliabilityCached(x, n, p);
    }

    /** The blocks on the path from s to t, each reduced to its core; empty if no path can exist. */
    public List<Block> decompose(int s, int t) {
        if (s == t) {
            throw new IllegalArgumentException("s and t must differ");
        }
        List<List<Integer>> blocks = biconnectedComponents();
        Map<Integer, List<Integer>> blocksOf = new HashMap<>();
        for (int b = 0; b < blocks.size(); b++) {
            Set<Integer> vs = new HashSet<>();
            for (int e : blocks.get(b)) {
                vs.add(edges[e][0]);
                vs.add(edges[e][1]);
            }
            for (int v : vs) {
                blocksOf.computeIfAbsent(v, k -> new ArrayList<>()).add(b);
            }
        }
        if (!blocksOf.containsKey(s) || !blocksOf.containsKey(t)) {
            return List.of();
        }
        List<Integer> path = treePath(blocks.size(), blocksOf, s, t);
        if (path == null) {
            return List.of();
        }
        List<Block> out = new ArrayList<>();
        int current = s;
        for (int i = 0; i < path.size(); i++) {
            int node = path.get(i);
            if (node >= blocks.size()) {
                continue;
            }
            int exit = t;
            for (int j = i + 1; j < path.size(); j++) {
                if (path.get(j) >= blocks.size()) {
                    exit = path.get(j) - blocks.size();
                    break;
                }
            }
            out.add(new Block(current, exit, reduce(blocks.get(node), current, exit)));
            current = exit;
        }
        return out;
    }

    /** Reliability from s to t: the product over the blocks of the reliability of their cores. */
    public double reliability(int s, int t, double[] p) {
        List<Block> blocks = decompose(s, t);
        if (blocks.isEmpty()) {
            return 0;
        }
        double r = 1;
        for (Block b : blocks) {
            r *= coreReliability(b, p);
        }
        return r;
    }

    /**
     * Reliability of the closure pair (x, x). In a directed graph x is split into a source that keeps the
     * outgoing edges and a new sink that receives the incoming ones, so a cycle through x becomes a path.
     * In an undirected graph, which represents a symmetric property, any edge at x closes the walk x-y-x.
     * In a mixed graph both hold: (x, x) holds when an undirected edge at x is present, and otherwise when the graph
     * without the undirected edges at x, with x split, has a path from x to the sink. The undirected edges at x are
     * independent of the others, so Pr(x, x) = a + (1 - a) r, with a the probability that one of them is present and r
     * that reliability.
     */
    public double selfReliability(int x, double[] p) {
        if (mixed) {
            double any = undirectedAt(x, p);
            return any >= 1.0 ? 1.0
                    : org.probmat.prob.Probability.union(any, splitWithoutUndirectedAt(x).reliability(x, n, p));
        }
        if (!directed) {
            double any = 0;
            for (int e = 0; e < edges.length; e++) {
                if (edges[e][0] == x || edges[e][1] == x) {
                    any = org.probmat.prob.Probability.union(any, p[e]);
                }
            }
            return any;
        }
        int[][] split = new int[edges.length][];
        for (int e = 0; e < edges.length; e++) {
            split[e] = new int[] {edges[e][0], edges[e][1] == x ? n : edges[e][1]};
        }
        return new TwoTerminal(n + 1, split, true).reliability(x, n, p);
    }

    /** The probability that an undirected edge at x is present. */
    private double undirectedAt(int x, double[] p) {
        double any = 0;
        for (int e = 0; e < edges.length; e++) {
            if (undirected[e] && (edges[e][0] == x || edges[e][1] == x)) {
                any = org.probmat.prob.Probability.union(any, p[e]);
            }
        }
        return any;
    }

    /**
     * The mixed graph with x split into itself, which keeps the edges out of x, and a new sink n, which receives the
     * directed edges into x; the undirected edges at x become self-loops at n, which no path uses. The edges keep
     * their indices, so the probabilities of this graph apply.
     */
    private TwoTerminal splitWithoutUndirectedAt(int x) {
        int[][] split = new int[edges.length][];
        boolean[] und = new boolean[edges.length];
        for (int e = 0; e < edges.length; e++) {
            if (undirected[e] && (edges[e][0] == x || edges[e][1] == x)) {
                split[e] = new int[] {n, n};
            } else {
                split[e] = new int[] {edges[e][0], edges[e][1] == x ? n : edges[e][1]};
                und[e] = undirected[e];
            }
        }
        return new TwoTerminal(n + 1, split, und);
    }

    /** Reliability of a core by enumerating the worlds of its edges, which are independent. */
    public double coreReliability(Block b, double[] p) {
        List<Edge> core = b.core();
        if (core.isEmpty()) {
            return 0;
        }
        double[] q = new double[core.size()];
        int[][] es = new int[core.size()][];
        boolean[] und = new boolean[core.size()];
        for (int i = 0; i < core.size(); i++) {
            q[i] = core.get(i).label().probability(p);
            es[i] = new int[] {core.get(i).u(), core.get(i).v()};
            und[i] = core.get(i).undirected();
        }
        return enumerate(n, es, und, b.entry(), b.exit(), q);
    }

    /** Reference: two-terminal reliability by enumerating every subset of the edges. */
    public static double enumerate(int vertices, int[][] es, boolean directed, int s, int t, double[] p) {
        return enumerate(vertices, es, uniform(es.length, !directed), s, t, p);
    }

    /**
     * Reference: two-terminal reliability by enumerating every subset of the edges, of a mixed graph whose edge i is
     * undirected when undirected[i]; an undirected edge is one variable that both directions use. The worlds are
     * summed in the order of their masks. The test of reachability works on bit sets of the at most 50 vertices of
     * the edges and the terminals; it decides the same worlds as a breadth-first search, so the sum does not depend on
     * it, bit for bit.
     */
    public static double enumerate(int vertices, int[][] es, boolean[] undirected, int s, int t, double[] p) {
        if (es.length > 24) {
            throw new IllegalArgumentException(es.length + " edges, at most 24");
        }
        Map<Integer, Integer> local = new HashMap<>();
        local.put(s, 0);
        local.putIfAbsent(t, local.size());
        long[] tailBit = new long[es.length];
        long[] headBit = new long[es.length];
        double[] absent = new double[es.length];
        for (int i = 0; i < es.length; i++) {
            tailBit[i] = 1L << local.computeIfAbsent(es[i][0], k -> local.size());
            headBit[i] = 1L << local.computeIfAbsent(es[i][1], k -> local.size());
            absent[i] = 1 - p[i];
        }
        long target = 1L << local.get(t);
        double total = 0;
        for (long mask = 0; mask < (1L << es.length); mask++) {
            if ((mask & 1023) == 0) org.probmat.prob.EvaluationDeadline.check();
            if (!reaches(tailBit, headBit, undirected, target, mask)) {
                continue;
            }
            double w = 1;
            for (int i = 0; i < es.length; i++) {
                w *= ((mask >>> i) & 1) != 0 ? p[i] : absent[i];
            }
            if (w != 0) {
                total += w;
            }
        }
        // Summing disjoint worlds can round a probability of one slightly above one.
        return Math.min(1.0, total);
    }

    /**
     * Whether the vertex of the bit target is reachable from the vertex of bit 1 over the edges in mask; edge i goes
     * from the vertex of tailBit[i] to that of headBit[i], and back when undirected[i].
     */
    private static boolean reaches(long[] tailBit, long[] headBit, boolean[] undirected, long target, long mask) {
        long reached = 1L;
        boolean grew = true;
        while ((reached & target) == 0) {
            if (!grew) {
                return false;
            }
            grew = false;
            for (long m = mask; m != 0; m &= m - 1) {
                int i = Long.numberOfTrailingZeros(m);
                if ((reached & tailBit[i]) != 0) {
                    if ((reached & headBit[i]) == 0) {
                        reached |= headBit[i];
                        grew = true;
                    }
                } else if (undirected[i] && (reached & headBit[i]) != 0) {
                    reached |= tailBit[i];
                    grew = true;
                }
            }
        }
        return true;
    }

    /** Hopcroft-Tarjan on the underlying undirected multigraph; self-loops belong to no block. */
    List<List<Integer>> biconnectedComponents() {
        List<List<int[]>> adj = new ArrayList<>();
        for (int v = 0; v < n; v++) {
            adj.add(new ArrayList<>());
        }
        for (int e = 0; e < edges.length; e++) {
            int u = edges[e][0];
            int v = edges[e][1];
            if (u != v) {
                adj.get(u).add(new int[] {v, e});
                adj.get(v).add(new int[] {u, e});
            }
        }
        int[] disc = new int[n];
        int[] low = new int[n];
        Arrays.fill(disc, -1);
        int time = 0;
        List<List<Integer>> blocks = new ArrayList<>();
        Deque<Integer> edgeStack = new ArrayDeque<>();
        int[] parentEdge = new int[n];
        int[] next = new int[n];
        int[] stack = new int[n];
        for (int root = 0; root < n; root++) {
            if (disc[root] >= 0) {
                continue;
            }
            int sp = 0;
            stack[sp++] = root;
            disc[root] = low[root] = time++;
            parentEdge[root] = -1;
            next[root] = 0;
            while (sp > 0) {
                int v = stack[sp - 1];
                if (next[v] < adj.get(v).size()) {
                    int[] we = adj.get(v).get(next[v]++);
                    int w = we[0];
                    int e = we[1];
                    if (e == parentEdge[v]) {
                        continue;
                    }
                    if (disc[w] < 0) {
                        edgeStack.push(e);
                        disc[w] = low[w] = time++;
                        parentEdge[w] = e;
                        next[w] = 0;
                        stack[sp++] = w;
                    } else if (disc[w] < disc[v]) {
                        edgeStack.push(e);
                        low[v] = Math.min(low[v], disc[w]);
                    }
                } else {
                    sp--;
                    if (sp > 0) {
                        int u = stack[sp - 1];
                        low[u] = Math.min(low[u], low[v]);
                        if (low[v] >= disc[u]) {
                            List<Integer> block = new ArrayList<>();
                            int e;
                            do {
                                e = edgeStack.pop();
                                block.add(e);
                            } while (e != parentEdge[v]);
                            blocks.add(block);
                        }
                    }
                }
            }
        }
        return blocks;
    }

    /** Path in the block-cut tree; block nodes are 0..B-1, the cut vertex c is node B + c. */
    private List<Integer> treePath(int nBlocks, Map<Integer, List<Integer>> blocksOf, int s, int t) {
        Map<Integer, List<Integer>> tree = new HashMap<>();
        for (Map.Entry<Integer, List<Integer>> e : blocksOf.entrySet()) {
            if (e.getValue().size() > 1) {
                int cut = nBlocks + e.getKey();
                for (int b : e.getValue()) {
                    tree.computeIfAbsent(cut, k -> new ArrayList<>()).add(b);
                    tree.computeIfAbsent(b, k -> new ArrayList<>()).add(cut);
                }
            }
        }
        int start = blocksOf.get(s).size() > 1 ? nBlocks + s : blocksOf.get(s).get(0);
        int goal = blocksOf.get(t).size() > 1 ? nBlocks + t : blocksOf.get(t).get(0);
        Map<Integer, Integer> parent = new LinkedHashMap<>();
        parent.put(start, -1);
        Deque<Integer> queue = new ArrayDeque<>(List.of(start));
        while (!queue.isEmpty()) {
            int u = queue.poll();
            if (u == goal) {
                List<Integer> path = new ArrayList<>();
                for (int x = goal; x != -1; x = parent.get(x)) {
                    path.add(0, x);
                }
                return path;
            }
            for (int w : tree.getOrDefault(u, List.of())) {
                if (!parent.containsKey(w)) {
                    parent.put(w, u);
                    queue.add(w);
                }
            }
        }
        return null;
    }

    /**
     * Series-parallel reduction of one block between entry a and exit b, after keeping the edges on walks from a to b
     * ({@link CoreReducer#onWalks}). A block whose edges are all directed or all undirected is reduced as in a
     * directed or an undirected graph; a block with edges of both kinds by the rules of the mixed graph in the class
     * comment.
     */
    List<Edge> reduce(List<Integer> blockEdges, int a, int b) {
        blockEdges = onWalks(blockEdges, a, b);
        List<Edge> es = new ArrayList<>();
        boolean anyUndirected = false;
        boolean anyDirected = false;
        for (int e : blockEdges) {
            es.add(new Edge(edges[e][0], edges[e][1], Label.leaf(e), undirected[e]));
            anyUndirected |= undirected[e];
            anyDirected |= !undirected[e];
        }
        boolean allDirected = !anyUndirected;
        boolean both = anyUndirected && anyDirected;
        boolean changed = true;
        while (changed) {
            changed = false;
            List<Edge> kept = new ArrayList<>();
            for (Edge e : es) {
                boolean useless = e.u() == e.v()
                    || (!e.undirected() && (e.v() == a || e.u() == b));
                if (useless) {
                    continue;
                }
                if (both && e.undirected() && (e.u() == a || e.v() == a || e.u() == b || e.v() == b)) {
                    kept.add(orientAtTerminals(e, a, b));
                    changed = true;
                } else {
                    kept.add(e);
                }
            }
            changed |= kept.size() != es.size();
            es = kept;

            Map<List<Integer>, List<Edge>> groups = new LinkedHashMap<>();
            for (Edge e : es) {
                List<Integer> key = !e.undirected() || e.u() < e.v() ? List.of(e.u(), e.v()) : List.of(e.v(), e.u());
                if (both) {
                    key = List.of(key.get(0), key.get(1), e.undirected() ? 1 : 0);
                }
                groups.computeIfAbsent(key, k -> new ArrayList<>()).add(e);
            }
            if (groups.size() < es.size()) {
                changed = true;
                es = new ArrayList<>();
                for (Map.Entry<List<Integer>, List<Edge>> g : groups.entrySet()) {
                    List<Edge> same = g.getValue();
                    if (same.size() == 1) {
                        es.add(same.get(0));
                    } else {
                        List<Label> kids = new ArrayList<>();
                        for (Edge e : same) {
                            kids.add(e.label());
                        }
                        es.add(new Edge(g.getKey().get(0), g.getKey().get(1), new Label(-1, false, kids),
                                same.get(0).undirected()));
                    }
                }
            }

            Map<Integer, List<Edge>> in = new HashMap<>();
            Map<Integer, List<Edge>> out = new HashMap<>();
            Map<Integer, List<Edge>> incident = new HashMap<>();
            for (Edge e : es) {
                out.computeIfAbsent(e.u(), k -> new ArrayList<>()).add(e);
                in.computeIfAbsent(e.v(), k -> new ArrayList<>()).add(e);
                incident.computeIfAbsent(e.u(), k -> new ArrayList<>()).add(e);
                incident.computeIfAbsent(e.v(), k -> new ArrayList<>()).add(e);
            }
            for (int w : incident.keySet()) {
                if (w == a || w == b) {
                    continue;
                }
                List<Edge> inc = incident.get(w);
                if (allDirected) {
                    List<Edge> win = in.getOrDefault(w, List.of());
                    List<Edge> wout = out.getOrDefault(w, List.of());
                    if (win.isEmpty() || wout.isEmpty()) {
                        es.removeAll(inc);
                        changed = true;
                        break;
                    }
                    if (win.size() == 1 && wout.size() == 1) {
                        Edge e1 = win.get(0);
                        Edge e2 = wout.get(0);
                        es.remove(e1);
                        es.remove(e2);
                        es.add(new Edge(e1.u(), e2.v(), new Label(-1, true, List.of(e1.label(), e2.label())), false));
                        changed = true;
                        break;
                    }
                } else if (!both) {
                    if (inc.size() == 1) {
                        es.removeAll(inc);
                        changed = true;
                        break;
                    }
                    if (inc.size() == 2) {
                        Edge e1 = inc.get(0);
                        Edge e2 = inc.get(1);
                        int u = e1.u() == w ? e1.v() : e1.u();
                        int v = e2.u() == w ? e2.v() : e2.u();
                        es.remove(e1);
                        es.remove(e2);
                        es.add(new Edge(u, v, new Label(-1, true, List.of(e1.label(), e2.label())), true));
                        changed = true;
                        break;
                    }
                } else if (reduceMixedVertex(es, w, inc)) {
                    changed = true;
                    break;
                }
            }
        }
        return es;
    }

    /**
     * An undirected edge at the entry a or the exit b of a mixed block as a directed edge: a simple path from a to b
     * starts at a and ends at b, so it can only leave a and enter b.
     */
    private static Edge orientAtTerminals(Edge e, int a, int b) {
        if (e.u() == a || e.v() == b) {
            return new Edge(e.u(), e.v(), e.label(), false);
        }
        return new Edge(e.v(), e.u(), e.label(), false);
    }

    /**
     * One step of the reduction of a mixed block at the non-terminal vertex w with the edges inc; false if no rule of
     * the class comment applies. U, I and O are the undirected edges at w and the directed ones into and out of it.
     */
    private static boolean reduceMixedVertex(List<Edge> es, int w, List<Edge> inc) {
        List<Edge> und = new ArrayList<>();
        int ins = 0;
        int outs = 0;
        for (Edge e : inc) {
            if (e.undirected()) {
                und.add(e);
            } else if (e.v() == w) {
                ins++;
            } else {
                outs++;
            }
        }
        if (und.isEmpty() && (ins == 0 || outs == 0) || inc.size() == 1) {
            es.removeAll(inc);
            return true;
        }
        if (inc.size() == 2) {
            Edge e1 = inc.get(0);
            Edge e2 = inc.get(1);
            if (e1.undirected() && e2.undirected()) {
                es.remove(e1);
                es.remove(e2);
                es.add(new Edge(other(e1, w), other(e2, w), new Label(-1, true, List.of(e1.label(), e2.label())),
                        true));
                return true;
            }
            Edge first;
            Edge second;
            if (!e1.undirected() && e1.v() == w || !e2.undirected() && e2.u() == w) {
                first = e1;
                second = e2;
            } else {
                first = e2;
                second = e1;
            }
            es.remove(e1);
            es.remove(e2);
            es.add(new Edge(other(first, w), other(second, w),
                    new Label(-1, true, List.of(first.label(), second.label())), false));
            return true;
        }
        if (und.size() == 1 && (ins == 0 || outs == 0)) {
            Edge e = und.get(0);
            es.remove(e);
            es.add(ins == 0 ? new Edge(other(e, w), w, e.label(), false) : new Edge(w, other(e, w), e.label(), false));
            return true;
        }
        return false;
    }

    private static int other(Edge e, int w) {
        return e.u() == w ? e.v() : e.u();
    }
}
