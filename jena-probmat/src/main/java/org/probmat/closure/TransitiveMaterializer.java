package org.probmat.closure;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.BasicForwardRuleInfGraph;
import org.apache.jena.reasoner.rulesys.ClauseEntry;
import org.apache.jena.reasoner.rulesys.Functor;
import org.apache.jena.reasoner.rulesys.Node_RuleVariable;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.reasoner.rulesys.impl.BindingVector;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.probmat.rete.FiringListener;
import org.probmat.rete.RecordingInfGraph;

/**
 * Forward materialization with the transitive rules taken out of the RETE network.
 * <p>
 * A rule (?x P ?y) (?y P ?z) -> (?x P ?z) fires once per path of length two, which is cubic in the size of a
 * connected component. The materializer removes these rules and lets RETE reach its fixpoint. Each transitive
 * property keeps its closure over integer node ids ({@link Closure}): union-find components for a symmetric property,
 * adjacency lists otherwise. After every RETE fixpoint the closures take the P triples that are new since the last
 * round, and the closures that other rules read hand the pairs that RETE lacks to RETE as deductions, so that the
 * other rules fire on them. The rounds repeat until no pair is new. The rules are monotone, so the result equals the
 * materialization of stock RETE with the transitive rules kept.
 * <p>
 * A property that no other rule reads, apart from its own symmetry rule, keeps its pairs in the closure module: RETE
 * never sees them, and {@link #materialization()} exposes them through {@link ClosureGraph}. With
 * {@code -Dprobmat.closureView=false} every closure feeds RETE instead. The P triples that are not closure pairs are
 * the edges of the closure.
 * <p>
 * The class rules (?x rdf:type A) -> (?x rdf:type B) into classes that neither another rule nor the listener reads
 * stay out of RETE as well; {@link ClassHierarchy} adds their part of the rdf:type closure to the materialization.
 * <p>
 * A rule whose head is one ground triple that no rule reads, such as a rule that derives bottom, changes nothing that
 * another rule sees. RETE would still keep every match of each of its premises in a join queue, which for tens of
 * thousands of disjointness axioms is many matches per fact. Such a rule with only triple patterns in its body gets no
 * part of the network; after the fixpoint its body is matched against the RETE graph by index lookups, and each match
 * goes to the listener as a firing. The listener therefore sees these firings after all others. On with the indexed
 * engine unless -Dprobmat.groundHeads=rete.
 */
public final class TransitiveMaterializer {

    /** The transitive properties of a rule set and the remaining rules. */
    public record Split(List<Node> transitive, List<Rule> others) {}

    /**
     * Whether closures that no other rule reads keep their pairs out of RETE: on unless -Dprobmat.closureView=false,
     * read when a materializer is built.
     */
    static boolean viewEnabled() {
        return !"false".equals(System.getProperty("probmat.closureView"));
    }

    /**
     * Whether the rules with a ground head that no rule reads are matched after the fixpoint: with the indexed engine
     * unless -Dprobmat.groundHeads=rete, read when a materializer is built.
     */
    static boolean groundHeadsDeferred() {
        return ClassHierarchy.enabled() && !"rete".equals(System.getProperty("probmat.groundHeads"));
    }

    private final Split split;
    private final ClassHierarchy hierarchy;
    private final Map<Node, Closure> closures = new LinkedHashMap<>();
    private final RecordingInfGraph graph;
    private final List<Rule> groundHeads;
    private final FiringListener listener;
    private final Set<Triple> edgeDerived = new HashSet<>();
    private final Map<Node, Set<Triple>> pending = new HashMap<>();
    private final Map<String, Double> profile = new LinkedHashMap<>();
    private Graph materialization;
    private int rounds;

    /** @param listener observes the firings of the remaining rules, or null */
    public TransitiveMaterializer(List<Rule> rules, Graph data, FiringListener listener) {
        this(rules, data, listener, true);
    }

    /** With extraction disabled, RETE records transitive rules along with all other rules. */
    public TransitiveMaterializer(List<Rule> rules, Graph data, FiringListener listener, boolean extractTransitive) {
        split = extractTransitive ? split(rules) : new Split(List.of(), rules);
        Set<Node> symmetric = symmetricProperties(split.others());
        boolean viewAllowed = viewEnabled();
        for (Node p : split.transitive()) {
            boolean view = viewAllowed && !readByOtherRules(p, split.others());
            closures.put(p, new Closure(p, symmetric.contains(p), view));
        }
        hierarchy = ClassHierarchy.of(split.others(), listener, split.transitive());
        groundHeads = groundHeadsDeferred() ? groundHeadRules(rules, split.others()) : List.of();
        this.listener = listener;
        Set<Rule> leftOut = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap<>());
        leftOut.addAll(hierarchy.leftOut());
        leftOut.addAll(groundHeads);
        graph = RecordingInfGraph.create(split.others(), data, (rule, env, head, fresh) -> {
            Node p = head.getPredicate();
            if (closures.containsKey(p)) {
                if (fresh) {
                    pending.computeIfAbsent(p, k -> new LinkedHashSet<>()).add(head);
                }
                if (!bodyUses(rule, p)) {
                    edgeDerived.add(head);
                }
            }
            if (listener != null) {
                listener.onFiring(rule, env, head, fresh);
            }
        }, leftOut);
    }

    /**
     * The candidates whose body is triple patterns only and whose head is one ground triple that no body pattern of
     * any rule can match.
     */
    static List<Rule> groundHeadRules(List<Rule> rules, List<Rule> candidates) {
        List<Rule> out = new ArrayList<>();
        Map<Triple, Boolean> read = new HashMap<>();
        for (Rule r : candidates) {
            if (r.headLength() != 1 || r.isBackward() || r.bodyLength() == 0
                    || !(r.getHeadElement(0) instanceof TriplePattern h) || !ground(h.getSubject())
                    || !ground(h.getPredicate()) || !ground(h.getObject())) {
                continue;
            }
            boolean patterns = true;
            for (ClauseEntry e : r.getBody()) {
                patterns &= e instanceof TriplePattern tp && plain(tp.getSubject()) && plain(tp.getPredicate())
                        && plain(tp.getObject());
            }
            if (patterns && !read.computeIfAbsent(h.asTriple(), t -> read(h, rules))) {
                out.add(r);
            }
        }
        return out;
    }

    private static boolean ground(Node n) {
        return n.isConcrete() && !Functor.isFunctor(n);
    }

    /** A rule variable or a ground term. */
    private static boolean plain(Node n) {
        return n instanceof Node_RuleVariable || ground(n);
    }

    private static boolean read(TriplePattern head, List<Rule> rules) {
        for (Rule r : rules) {
            for (ClauseEntry e : r.getBody()) {
                if (e instanceof TriplePattern tp) {
                    if (admits(tp.getSubject(), head.getSubject()) && admits(tp.getPredicate(), head.getPredicate())
                            && admits(tp.getObject(), head.getObject())) {
                        return true;
                    }
                } else if (!(e instanceof Functor)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean admits(Node pattern, Node value) {
        return !ground(pattern) || pattern.sameValueAs(value);
    }

    /**
     * Match the ground-head rules against the RETE graph, report every match to the listener and add the heads. Without
     * a listener one match per rule is enough.
     */
    private void fireGroundHeads() {
        Set<Triple> heads = new LinkedHashSet<>();
        long[] firings = new long[1];
        for (Rule r : groundHeads) {
            TriplePattern h = (TriplePattern) r.getHeadElement(0);
            Triple head = Triple.create(h.getSubject(), h.getPredicate(), h.getObject());
            boolean fresh = !graph.contains(head);
            if (match(r, 0, new Node[r.getNumVars()], head, fresh, firings) && fresh) {
                heads.add(head);
            }
        }
        profile.put("ground_head_rules", (double) groundHeads.size());
        profile.put("ground_head_firings", (double) firings[0]);
        if (!heads.isEmpty()) {
            graph.addDeductions(heads);
        }
    }

    /** Whether the body from clause i on has a match that extends env; every match is reported if there is a listener. */
    private boolean match(Rule r, int i, Node[] env, Triple head, boolean fresh, long[] firings) {
        if (i == r.bodyLength()) {
            firings[0]++;
            if (listener != null) {
                listener.onFiring(r, new BindingVector(env.clone()), head, fresh);
            }
            return true;
        }
        TriplePattern tp = (TriplePattern) r.getBodyElement(i);
        Node[] pattern = {tp.getSubject(), tp.getPredicate(), tp.getObject()};
        Node[] key = new Node[3];
        for (int k = 0; k < 3; k++) {
            // As RETE: a join is on equal terms, since its queues hash the bindings, while a constant of the pattern
            // matches by value, which for a literal is decided after the lookup.
            Node n = pattern[k] instanceof Node_RuleVariable v ? env[v.getIndex()] : pattern[k].isLiteral() ? null : pattern[k];
            key[k] = n == null ? Node.ANY : n;
        }
        boolean any = false;
        ExtendedIterator<Triple> it = graph.find(key[0], key[1], key[2]);
        try {
            while (it.hasNext()) {
                Triple t = it.next();
                Node[] value = {t.getSubject(), t.getPredicate(), t.getObject()};
                Node[] next = env;
                boolean ok = true;
                for (int k = 0; k < 3 && ok; k++) {
                    if (pattern[k] instanceof Node_RuleVariable v) {
                        Node bound = next[v.getIndex()];
                        if (bound == null) {
                            if (next == env) {
                                next = env.clone();
                            }
                            next[v.getIndex()] = value[k];
                        } else {
                            ok = bound.equals(value[k]);
                        }
                    } else {
                        ok = pattern[k].sameValueAs(value[k]);
                    }
                }
                if (ok && match(r, i + 1, next, head, fresh, firings)) {
                    any = true;
                    if (listener == null) {
                        return true;
                    }
                }
            }
        } finally {
            it.close();
        }
        return any;
    }

    private static boolean bodyUses(Rule rule, Node p) {
        for (int i = 0; i < rule.bodyLength(); i++) {
            if (rule.getBodyElement(i) instanceof TriplePattern tp && p.equals(tp.getPredicate())) {
                return true;
            }
        }
        return false;
    }

    /** The properties P with the rule (?x P ?y) -> (?y P ?x). */
    static Set<Node> symmetricProperties(List<Rule> rules) {
        Set<Node> out = new HashSet<>();
        for (Rule r : rules) {
            Node p = symmetryOf(r);
            if (p != null) {
                out.add(p);
            }
        }
        return out;
    }

    /** The property of an unconditional symmetry rule, or null. */
    public static Node symmetryOf(Rule r) {
        if (r.bodyLength() != 1 || r.headLength() != 1 || r.isBackward()
                || !(r.getBodyElement(0) instanceof TriplePattern b) || !(r.getHeadElement(0) instanceof TriplePattern h)) {
            return null;
        }
        Node p = b.getPredicate();
        boolean ok = p.isURI() && p.equals(h.getPredicate()) && b.getSubject().isVariable() && b.getObject().isVariable()
                && !b.getSubject().equals(b.getObject()) && h.getSubject().equals(b.getObject())
                && h.getObject().equals(b.getSubject());
        return ok ? p : null;
    }

    /**
     * Whether a rule other than the symmetry rule of p has a body element that can match a triple of p: a pattern
     * with predicate p or with a variable predicate, or a body element that is neither a pattern nor a functor, which
     * counts conservatively.
     */
    static boolean readByOtherRules(Node p, List<Rule> rules) {
        for (Rule r : rules) {
            if (p.equals(symmetryOf(r))) {
                continue;
            }
            for (int i = 0; i < r.bodyLength(); i++) {
                ClauseEntry e = r.getBodyElement(i);
                if (e instanceof TriplePattern tp) {
                    Node q = tp.getPredicate();
                    if (q.isVariable() || q.equals(p)) {
                        return true;
                    }
                } else if (!(e instanceof org.apache.jena.reasoner.rulesys.Functor)) {
                    return true;
                }
            }
        }
        return false;
    }

    /**
     * Whether some pair that a fed closure added was also derived by a rule whose body has no triple of the property,
     * which makes it an edge of the closure as well. Firings on such a pair that happened before it became an edge
     * are not repeated by RETE, so a filter that skipped them must not be trusted. A view closure adds no pair to RETE.
     */
    public boolean someClosurePairIsAlsoAnEdge() {
        for (Triple t : edgeDerived) {
            Closure c = closures.get(t.getPredicate());
            if (c != null && !c.view && c.isExtraPair(t.getSubject(), t.getObject())) {
                return true;
            }
        }
        return false;
    }

    /** Separate the rules of the shape (?x P ?y) (?y P ?z) -> (?x P ?z) from the others. */
    public static Split split(List<Rule> rules) {
        Set<Node> transitive = new LinkedHashSet<>();
        List<Rule> others = new ArrayList<>();
        for (Rule r : rules) {
            Node p = transitiveProperty(r);
            if (p == null) {
                others.add(r);
            } else {
                transitive.add(p);
            }
        }
        return new Split(new ArrayList<>(transitive), others);
    }

    /**
     * Whether closure edges depend on a closure result, directly or through other relations. A builtin in a rule body
     * tests the terms that the patterns bound and derives nothing, so it adds no dependency; a body element that is
     * neither a triple pattern with a named property nor a builtin counts conservatively.
     */
    public static boolean requiresRecordedLineage(List<Rule> rules) {
        Split parts = split(rules);
        Set<Node> transitive = new HashSet<>(parts.transitive());
        if (transitive.isEmpty()) {
            return false;
        }
        Map<Node, Set<Node>> dependencies = new HashMap<>();
        for (Rule r : parts.others()) {
            if (transitive.contains(symmetryOf(r))) {
                continue;
            }
            Set<Node> body = new HashSet<>();
            for (ClauseEntry c : r.getBody()) {
                if (c instanceof Functor) {
                    continue;
                }
                Node relation = relation(c);
                if (relation == null) {
                    return true;
                }
                body.add(relation);
            }
            for (ClauseEntry c : r.getHead()) {
                Node relation = relation(c);
                if (relation == null) {
                    return true;
                }
                dependencies.computeIfAbsent(relation, k -> new HashSet<>()).addAll(body);
            }
        }
        for (Node p : transitive) {
            List<Node> pending = new ArrayList<>(dependencies.getOrDefault(p, Set.of()));
            Set<Node> seen = new HashSet<>();
            while (!pending.isEmpty()) {
                Node q = pending.remove(pending.size() - 1);
                if (transitive.contains(q)) {
                    return true;
                }
                if (seen.add(q)) {
                    pending.addAll(dependencies.getOrDefault(q, Set.of()));
                }
            }
        }
        return false;
    }

    /**
     * As {@link #requiresRecordedLineage(List)}, leaving out the rules that cannot fire on the data. A rule is live
     * when every body pattern with a named property reads a property that the data asserts or a live rule derives; a
     * pattern with a variable property reads anything, and a live head with a variable property derives every
     * property. The equality rules of a rule set, which read owl:sameAs, are therefore left out when no owl:sameAs
     * triple is asserted and no rule derives one, and do not force recorded lineage by themselves.
     */
    public static boolean requiresRecordedLineage(List<Rule> rules, Graph data) {
        return requiresRecordedLineage(liveRules(rules, p -> data.contains(Node.ANY, p, Node.ANY)));
    }

    /** The rules that can fire given which properties the data asserts, in their order. */
    static List<Rule> liveRules(List<Rule> rules, java.util.function.Predicate<Node> asserted) {
        Map<Node, Boolean> present = new HashMap<>();
        Set<Node> derivable = new HashSet<>();
        Set<Rule> live = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap<>());
        boolean anyProperty = false;
        boolean changed = true;
        while (changed) {
            changed = false;
            for (Rule r : rules) {
                if (live.contains(r)) {
                    continue;
                }
                boolean ok = true;
                for (ClauseEntry c : r.getBody()) {
                    if (c instanceof TriplePattern tp && tp.getPredicate().isURI() && !anyProperty
                            && !derivable.contains(tp.getPredicate())
                            && !present.computeIfAbsent(tp.getPredicate(), asserted::test)) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) {
                    continue;
                }
                live.add(r);
                changed = true;
                for (ClauseEntry c : r.getHead()) {
                    if (c instanceof TriplePattern tp) {
                        if (tp.getPredicate().isURI()) {
                            derivable.add(tp.getPredicate());
                        } else {
                            anyProperty = true;
                        }
                    }
                }
            }
        }
        List<Rule> out = new ArrayList<>();
        for (Rule r : rules) {
            if (live.contains(r)) {
                out.add(r);
            }
        }
        return out;
    }

    private static Node relation(ClauseEntry clause) {
        if (!(clause instanceof TriplePattern t) || !t.getPredicate().isURI()) {
            return null;
        }
        if (org.apache.jena.vocabulary.RDF.type.asNode().equals(t.getPredicate())) {
            return t.getObject().isURI() ? t.getObject() : null;
        }
        return t.getPredicate();
    }

    /** The property P if the rule is exactly the transitivity rule of P, otherwise null. */
    static Node transitiveProperty(Rule r) {
        if (r.bodyLength() != 2 || r.headLength() != 1 || r.isBackward()) {
            return null;
        }
        if (!(r.getHeadElement(0) instanceof TriplePattern h)
                || !(r.getBodyElement(0) instanceof TriplePattern b0)
                || !(r.getBodyElement(1) instanceof TriplePattern b1)) {
            return null;
        }
        Node p = h.getPredicate();
        if (!p.isURI() || !p.equals(b0.getPredicate()) || !p.equals(b1.getPredicate())) {
            return null;
        }
        Node x = h.getSubject();
        Node z = h.getObject();
        for (TriplePattern[] order : new TriplePattern[][] {{b0, b1}, {b1, b0}}) {
            Node y = order[0].getObject();
            if (order[0].getSubject().equals(x) && order[1].getSubject().equals(y) && order[1].getObject().equals(z)
                    && x.isVariable() && y.isVariable() && z.isVariable()
                    && !x.equals(y) && !y.equals(z) && !x.equals(z)) {
                return p;
            }
        }
        return null;
    }

    /** Run RETE and the closure rounds to the fixpoint; returns the RETE graph. */
    public BasicForwardRuleInfGraph run() {
        if (materialization != null) {
            return graph;
        }
        long t0 = System.nanoTime();
        graph.prepare();
        time("prepare_s", t0);
        long t1 = System.nanoTime();
        for (Closure c : closures.values()) {
            graph.getRawGraph().find(Node.ANY, c.p, Node.ANY).forEachRemaining(c::addEdge);
        }
        time("closure_s", t1);
        while (true) {
            long t2 = System.nanoTime();
            for (Map.Entry<Node, Set<Triple>> e : pending.entrySet()) {
                Closure c = closures.get(e.getKey());
                e.getValue().forEach(c::addEdge);
            }
            pending.clear();
            List<Triple> fresh = new ArrayList<>();
            for (Closure c : closures.values()) {
                c.newPairs(fresh);
            }
            time("closure_s", t2);
            if (fresh.isEmpty()) {
                break;
            }
            rounds++;
            long t3 = System.nanoTime();
            graph.addDeductions(fresh);
            time("add_deductions_s", t3);
            profile.merge("pairs_added_to_rete", (double) fresh.size(), Double::sum);
        }
        long t5 = System.nanoTime();
        fireGroundHeads();
        time("ground_heads_s", t5);
        long t4 = System.nanoTime();
        List<Closure> views = new ArrayList<>();
        for (Closure c : closures.values()) {
            c.finish();
            if (c.view) {
                views.add(c);
            }
        }
        Graph closed = views.isEmpty() ? graph : new ClosureGraph(graph, views);
        time("closure_s", t4);
        profile.put("view_pairs", (double) (closed instanceof ClosureGraph cg ? cg.viewPairs() : 0));
        materialization = hierarchy.view(graph, closed);
        graph.seal();
        profile.putAll(hierarchy.profile());
        return graph;
    }

    private void time(String key, long start) {
        profile.merge(key, (System.nanoTime() - start) / 1e9, Double::sum);
    }

    /**
     * The materialization after {@link #run()}: the RETE graph, plus the pairs of the closures that kept them and the
     * rdf:type triples of the classes that {@link ClassHierarchy} kept out of RETE, as one read-only graph. Equal,
     * triple for triple, to the materialization of stock RETE with the transitive and class rules.
     */
    public Graph materialization() {
        if (materialization == null) {
            throw new IllegalStateException("run() first");
        }
        return materialization;
    }

    /** Seconds per phase, the pairs that went to RETE, and the pairs that stayed in the closure module. */
    public Map<String, Double> profile() {
        return profile;
    }

    /** The transitive properties whose pairs stay in the closure module. */
    public Set<Node> viewProperties() {
        Set<Node> out = new LinkedHashSet<>();
        closures.values().stream().filter(c -> c.view).forEach(c -> out.add(c.p));
        return out;
    }

    public Split split() {
        return split;
    }

    public BasicForwardRuleInfGraph graph() {
        return graph;
    }

    /** The number of rounds that handed closure pairs to RETE. */
    public int rounds() {
        return rounds;
    }

    /**
     * The closure pairs of P that are not P triples of RETE's own: the pairs that a fed closure added to RETE, or,
     * after {@link #run()}, the pairs that a view closure keeps. During the run a view closure reports none.
     */
    public Set<Triple> closurePairs(Node p) {
        Closure c = closures.get(p);
        return c == null ? Set.of() : c.pairSet();
    }

    /**
     * The P triples that are asserted or derived by rules whose bodies have no P triple: the edges of the closure.
     * A closure pair that such a rule also derives is an edge as well.
     */
    public Set<Triple> edges(Node p) {
        Set<Triple> out = new HashSet<>(graph.getRawGraph().find(Node.ANY, p, Node.ANY).toList());
        for (Triple t : edgeDerived) {
            if (t.getPredicate().equals(p)) {
                out.add(t);
            }
        }
        return out;
    }
}
