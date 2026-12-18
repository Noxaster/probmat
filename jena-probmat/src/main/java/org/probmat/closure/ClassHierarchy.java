package org.probmat.closure;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.ClauseEntry;
import org.apache.jena.reasoner.rulesys.Functor;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.probmat.rete.FiringListener;
import org.probmat.rete.IndexedReteEngine;

/**
 * The class hierarchy of a rule set: its class rules (?x rdf:type A) -> (?x rdf:type B), the classes that RETE needs,
 * and the rdf:type closure of the other classes, which stays out of RETE.
 * <p>
 * A class is <em>needed</em> when a rule other than a class rule can read its triples, or when the listener of the
 * firings observes them (a {@link org.probmat.lineage.LineageRecorder} observes the classes of its scope). A class is
 * <em>live</em> when it or a class above it in the hierarchy is needed, and <em>dead</em> otherwise. The triples of a
 * dead class reach no rule but class rules into other dead classes, and no firing that the listener observes. So the
 * class rules into dead classes are left out of the RETE network ({@link IndexedReteEngine}), and their part of the
 * closure is computed afterwards by traversing the omitted rules once per individual, and kept as a view
 * ({@link ClassGraph}), as {@link Closure} keeps the pairs of a transitive property that no other rule reads.
 * <p>
 * The class rules into live classes stay in RETE, which the indexed engine hands only the triples of their body
 * class. They fire at the same points of the materialization as without the view, so the listener observes the same firings in
 * the same order and the lineage store, its numbering and every DNF built from it stay the same. Computing the closure
 * of the live classes from ancestor sets and feeding it back to RETE in rounds, as {@link Closure} feeds the pairs of
 * a transitive property, would record the same derivations in another order; the order of the terms and variables of
 * a DNF follows that order, and the probabilities computed from it could change in the last bits.
 * <p>
 * The module is on unless -Dprobmat.classHierarchy=false, which gives Jena's own RETE engine with every rule; with
 * -Dprobmat.classView=false it keeps the indexed engine and leaves every class rule in RETE.
 */
public final class ClassHierarchy {
    static final Node TYPE = RDF.type.asNode();

    /** Whether the indexed engine and the class view are on: unless -Dprobmat.classHierarchy=false. */
    public static boolean enabled() {
        return !"false".equals(System.getProperty("probmat.classHierarchy"));
    }

    static boolean viewEnabled() {
        return enabled() && !"false".equals(System.getProperty("probmat.classView"));
    }

    private final Map<Node, Integer> ids = new HashMap<>();
    private final List<Node> classes = new ArrayList<>();
    /** Per class: the head classes of the class rules left out of RETE whose body is that class. */
    private int[][] deadUp = new int[0][];
    private int[] deadUpLength = new int[0];
    private boolean[] dead = new boolean[0];
    private final Set<Rule> leftOut = Collections.newSetFromMap(new IdentityHashMap<>());
    private final Map<String, Double> profile = new LinkedHashMap<>();
    private int classRules;
    private String allNeededBecause;

    private ClassHierarchy() {
    }

    /**
     * The class rules into dead classes of the rules, given the listener of their firings.
     *
     * @param rules the rules that RETE would run
     * @param listener the listener of the firings, or null
     * @param transitive the properties whose closure another module computes
     */
    public static ClassHierarchy of(List<Rule> rules, FiringListener listener, Collection<Node> transitive) {
        ClassHierarchy h = new ClassHierarchy();
        h.analyse(rules, listener, transitive);
        return h;
    }

    /** The two classes of a rule (?x rdf:type A) -> (?x rdf:type B), or null for any other rule. */
    static Node[] classRule(Rule r) {
        if (r.isBackward() || r.bodyLength() != 1 || r.headLength() != 1
                || !(r.getBodyElement(0) instanceof TriplePattern b) || !(r.getHeadElement(0) instanceof TriplePattern h)) {
            return null;
        }
        if (!TYPE.equals(b.getPredicate()) || !TYPE.equals(h.getPredicate()) || !b.getSubject().isVariable()
                || !b.getSubject().equals(h.getSubject()) || !b.getObject().isURI() || !h.getObject().isURI()) {
            return null;
        }
        return new Node[] {b.getObject(), h.getObject()};
    }

    private int id(Node c) {
        Integer i = ids.get(c);
        if (i != null) {
            return i;
        }
        int k = classes.size();
        ids.put(c, k);
        classes.add(c);
        return k;
    }

    private void analyse(List<Rule> rules, FiringListener listener, Collection<Node> transitive) {
        List<Rule> classRuleList = new ArrayList<>();
        List<int[]> edges = new ArrayList<>();
        java.util.Set<Node> needed = new java.util.HashSet<>();
        if (!viewEnabled()) {
            allNeededBecause = "the class view is off";
        } else if (transitive.contains(TYPE)) {
            allNeededBecause = "rdf:type is transitive";
        }
        for (Rule r : rules) {
            Node[] ab = classRule(r);
            if (ab != null) {
                classRuleList.add(r);
                edges.add(new int[] {id(ab[0]), id(ab[1])});
                continue;
            }
            String why = readsClasses(r, needed);
            if (why != null && allNeededBecause == null) {
                allNeededBecause = why + ": " + r.toShortString();
            }
        }
        classRules = classRuleList.size();
        profile.put("class_rules", (double) classRules);
        int n = classes.size();
        dead = new boolean[n];
        if (allNeededBecause != null || classRules == 0) {
            profile.put("class_rules_left_out", 0.0);
            return;
        }
        boolean[] live = new boolean[n];
        List<Integer> stack = new ArrayList<>();
        for (int c = 0; c < n; c++) {
            Node cls = classes.get(c);
            boolean observed = listener != null && listener.observesClass(cls);
            if (observed || needed.contains(cls)) {
                live[c] = true;
                stack.add(c);
            }
        }
        int[][] down = adjacency(n, edges, false);
        while (!stack.isEmpty()) {
            int c = stack.remove(stack.size() - 1);
            for (int a : down[c]) {
                if (!live[a]) {
                    live[a] = true;
                    stack.add(a);
                }
            }
        }
        deadUp = new int[n][];
        deadUpLength = new int[n];
        for (int k = 0; k < classRuleList.size(); k++) {
            int a = edges.get(k)[0];
            int b = edges.get(k)[1];
            if (!live[b]) {
                leftOut.add(classRuleList.get(k));
                if (deadUp[a] == null) {
                    deadUp[a] = new int[2];
                } else if (deadUpLength[a] == deadUp[a].length) {
                    deadUp[a] = Arrays.copyOf(deadUp[a], 2 * deadUpLength[a]);
                }
                deadUp[a][deadUpLength[a]++] = b;
            }
        }
        int deadClasses = 0;
        for (int c = 0; c < n; c++) {
            dead[c] = !live[c];
            deadClasses += dead[c] ? 1 : 0;
        }
        profile.put("class_rules_left_out", (double) leftOut.size());
        profile.put("dead_classes", (double) deadClasses);
    }

    /**
     * Adds to needed the classes whose triples a rule other than a class rule can read; returns why the rule can read
     * the triples of every class, or null.
     */
    static String readsClasses(Rule r, java.util.Set<Node> needed) {
        if (r.isBackward()) {
            return "a backward rule";
        }
        for (ClauseEntry e : r.getBody()) {
            if (e instanceof TriplePattern tp) {
                Node p = tp.getPredicate();
                Node o = tp.getObject();
                if (p.isVariable()) {
                    return "a pattern with a variable predicate";
                }
                if (TYPE.equals(p)) {
                    if (o.isURI()) {
                        needed.add(o);
                    } else if (o.isVariable() || Functor.isFunctor(o)) {
                        return "a type pattern with a variable class";
                    }
                }
            } else {
                return "a body clause that is not a triple pattern";
            }
        }
        for (ClauseEntry e : r.getHead()) {
            if (!(e instanceof TriplePattern)) {
                return "a head clause that is not a triple pattern";
            }
        }
        return null;
    }

    private static int[][] adjacency(int n, List<int[]> edges, boolean up) {
        int[] count = new int[n];
        for (int[] e : edges) {
            count[up ? e[0] : e[1]]++;
        }
        int[][] out = new int[n][];
        for (int c = 0; c < n; c++) {
            out[c] = new int[count[c]];
        }
        int[] fill = new int[n];
        for (int[] e : edges) {
            int from = up ? e[0] : e[1];
            out[from][fill[from]++] = up ? e[1] : e[0];
        }
        return out;
    }

    /** The class rules that RETE leaves out, as given. */
    public Set<Rule> leftOut() {
        return Collections.unmodifiableSet(leftOut);
    }

    /** The number of class rules, those left out, the dead classes, and the size and time of the view. */
    public Map<String, Double> profile() {
        return profile;
    }

    /** Why every class is needed, or null when some may be dead. */
    public String allNeededBecause() {
        return allNeededBecause;
    }

    /**
     * The materialization with the closure of the dead classes added, once RETE has reached its fixpoint: for every
     * rdf:type triple of RETE, the dead ancestors of its class that RETE does not give the same individual.
     *
     * @param rete the RETE graph
     * @param materialization the materialization without the view, which may be rete itself
     */
    public Graph view(Graph rete, Graph materialization) {
        if (leftOut.isEmpty()) {
            return materialization;
        }
        long t0 = System.nanoTime();
        Map<Node, Integer> subjectIndex = new HashMap<>();
        List<Node> subjects = new ArrayList<>();
        int[][] own = new int[16][];
        int[] ownLength = new int[16];
        ExtendedIterator<Triple> it = rete.find(Node.ANY, TYPE, Node.ANY);
        try {
            while (it.hasNext()) {
                Triple t = it.next();
                Integer c = ids.get(t.getObject());
                if (c == null) {
                    continue;
                }
                Integer s = subjectIndex.get(t.getSubject());
                if (s == null) {
                    s = subjects.size();
                    subjectIndex.put(t.getSubject(), s);
                    subjects.add(t.getSubject());
                    if (s == own.length) {
                        own = Arrays.copyOf(own, 2 * s);
                        ownLength = Arrays.copyOf(ownLength, 2 * s);
                    }
                    own[s] = new int[2];
                } else if (ownLength[s] == own[s].length) {
                    own[s] = Arrays.copyOf(own[s], 2 * ownLength[s]);
                }
                own[s][ownLength[s]++] = c;
            }
        } finally {
            it.close();
        }
        int n = classes.size();
        int[] mark = new int[n];
        int[] queue = new int[n];
        int[][] classesOf = new int[subjects.size()][];
        int[] perClass = new int[n];
        long total = 0;
        for (int s = 0; s < subjects.size(); s++) {
            int stamp = s + 1;
            int tail = 0;
            for (int i = 0; i < ownLength[s]; i++) {
                int c = own[s][i];
                if (mark[c] != stamp) {
                    mark[c] = stamp;
                    queue[tail++] = c;
                }
            }
            int existing = tail;
            for (int head = 0; head < tail; head++) {
                int c = queue[head];
                for (int i = 0; i < deadUpLength[c]; i++) {
                    int d = deadUp[c][i];
                    if (mark[d] != stamp) {
                        mark[d] = stamp;
                        queue[tail++] = d;
                    }
                }
            }
            int[] view = Arrays.copyOfRange(queue, existing, tail);
            Arrays.sort(view);
            classesOf[s] = view;
            for (int d : view) {
                perClass[d]++;
            }
            total += view.length;
            own[s] = null;
        }
        int[][] subjectsOf = new int[n][];
        for (int c = 0; c < n; c++) {
            subjectsOf[c] = perClass[c] == 0 ? null : new int[perClass[c]];
        }
        int[] fill = new int[n];
        for (int s = 0; s < classesOf.length; s++) {
            for (int d : classesOf[s]) {
                subjectsOf[d][fill[d]++] = s;
            }
        }
        profile.put("class_view_triples", (double) total);
        profile.put("class_view_s", (System.nanoTime() - t0) / 1e9);
        return new ClassGraph(materialization, subjects, subjectIndex, classes, ids, classesOf, subjectsOf, total);
    }
}
