package org.probmat.rete;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.ForwardRuleInfGraphI;
import org.apache.jena.reasoner.rulesys.Functor;
import org.apache.jena.reasoner.rulesys.Node_RuleVariable;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.reasoner.rulesys.impl.RETEClauseFilter;
import org.apache.jena.reasoner.rulesys.impl.RETEEngine;
import org.apache.jena.reasoner.rulesys.impl.RETEQueue;
import org.apache.jena.reasoner.rulesys.impl.RETESourceNode;
import org.apache.jena.reasoner.rulesys.impl.RETETerminal;
import org.apache.jena.util.OneToManyMap;

/**
 * Jena's forward RETE engine with the clause filters of each predicate also indexed by a constant URI object.
 * <p>
 * {@link RETEEngine} indexes its clause filters by predicate only, so every rdf:type triple passes through the filter
 * of every pattern (?x rdf:type C) of every rule; with tens of thousands of subclass rules that dominates the
 * materialization. This engine hands a triple only to the filters that can match it: those of its predicate whose
 * object is its object or not a constant URI, then those of a variable predicate, each list in the order of
 * {@link RETEEngine}. A filter whose constant object differs from the triple's object fails its value test before it
 * binds anything, so leaving it out changes nothing: the rules fire in the same order, with the same bindings, and
 * add the same deductions in the same order as in {@link RETEEngine}.
 * <p>
 * Rules in the given left-out set get no filters, joins or terminal, so they never fire; their patterns still enter
 * the predicate patterns by which the engine selects the data it injects, so that the injected data, and their order,
 * stay those of {@link RETEEngine} with all rules. The compiler follows {@code RETEEngine.compile} of Jena 5.5.0.
 */
public class IndexedReteEngine extends RETEEngine {

    /** The rules that get no part of the network, by identity. */
    private Set<Rule> leftOut = Collections.newSetFromMap(new IdentityHashMap<>());

    /** The filters of one predicate (or of a variable predicate), by constant URI object and the others. */
    private static final class Dispatch {
        final Map<Node, int[]> byObject = new HashMap<>();
        int[] others = new int[0];
    }

    private RETEClauseFilter[] filters = new RETEClauseFilter[0];
    private Map<Node, Dispatch> dispatch = new HashMap<>();
    private Dispatch anyPredicate;

    public IndexedReteEngine(ForwardRuleInfGraphI parent, List<Rule> rules) {
        super(parent, rules);
    }

    /** Leave these rules out of the network; must be called before the engine compiles its rules. */
    public void leaveOut(Set<Rule> rules) {
        Set<Rule> s = Collections.newSetFromMap(new IdentityHashMap<>());
        s.addAll(rules);
        leftOut = s;
    }

    /** The number of rules left out of the network. */
    public int leftOutCount() {
        return leftOut.size();
    }

    @Override
    public void compile(List<Rule> rules, boolean ignoreBrules) {
        clauseIndex = new OneToManyMap<>();
        predicatePatterns = new OneToManyMap<>();
        wildcardRule = false;
        List<RETEClauseFilter> all = new ArrayList<>();
        Map<Node, Map<Node, List<Integer>>> byObject = new HashMap<>();
        Map<Node, List<Integer>> others = new HashMap<>();

        for (Rule rule : rules) {
            if (ignoreBrules && rule.isBackward()) {
                continue;
            }
            boolean out = leftOut.contains(rule);
            int numVars = rule.getNumVars();
            boolean[] seenVar = new boolean[numVars];
            RETESourceNode prior = null;

            for (int i = 0; i < rule.bodyLength(); i++) {
                Object clause = rule.getBodyElement(i);
                if (clause instanceof TriplePattern tp) {
                    Node predicate = tp.getPredicate();
                    Node object = tp.getObject();
                    if (out) {
                        if (predicate.isVariable()) {
                            wildcardRule = true;
                        } else if (!wildcardRule) {
                            recordPattern(predicate, object);
                        }
                        continue;
                    }
                    ArrayList<Node> clauseVars = new ArrayList<>(numVars);
                    RETEClauseFilter clauseNode = RETEClauseFilter.compile(tp, numVars, clauseVars);
                    Node key = predicate.isVariable() ? Node.ANY : predicate;
                    int position = all.size();
                    all.add(clauseNode);
                    if (object.isURI()) {
                        byObject.computeIfAbsent(key, k -> new HashMap<>()).computeIfAbsent(object, k -> new ArrayList<>())
                                .add(position);
                    } else {
                        others.computeIfAbsent(key, k -> new ArrayList<>()).add(position);
                    }
                    if (predicate.isVariable()) {
                        clauseIndex.put(Node.ANY, clauseNode);
                        wildcardRule = true;
                    } else {
                        clauseIndex.put(predicate, clauseNode);
                        if (!wildcardRule) {
                            recordPattern(predicate, object);
                        }
                    }

                    ArrayList<Byte> matchIndices = new ArrayList<>(numVars);
                    for (Iterator<Node> iv = clauseVars.iterator(); iv.hasNext();) {
                        int varIndex = ((Node_RuleVariable) iv.next()).getIndex();
                        if (seenVar[varIndex]) {
                            matchIndices.add(Byte.valueOf((byte) varIndex));
                        }
                        seenVar[varIndex] = true;
                    }

                    if (prior == null) {
                        prior = clauseNode;
                    } else {
                        RETEQueue leftQ = new RETEQueue(matchIndices);
                        RETEQueue rightQ = new RETEQueue(matchIndices);
                        leftQ.setSibling(rightQ);
                        rightQ.setSibling(leftQ);
                        clauseNode.setContinuation(rightQ);
                        prior.setContinuation(leftQ);
                        prior = leftQ;
                    }
                }
            }

            if (!out && prior != null) {
                RETETerminal term = createTerminal(rule);
                prior.setContinuation(term);
            }
        }

        if (wildcardRule) {
            predicatePatterns = null;
        }
        filters = all.toArray(new RETEClauseFilter[0]);
        dispatch = new HashMap<>();
        for (Map.Entry<Node, Map<Node, List<Integer>>> e : byObject.entrySet()) {
            Dispatch d = dispatch.computeIfAbsent(e.getKey(), k -> new Dispatch());
            e.getValue().forEach((o, positions) -> d.byObject.put(o, ints(positions)));
        }
        others.forEach((p, positions) -> dispatch.computeIfAbsent(p, k -> new Dispatch()).others = ints(positions));
        anyPredicate = dispatch.remove(Node.ANY);
    }

    private static int[] ints(List<Integer> xs) {
        int[] out = new int[xs.size()];
        for (int i = 0; i < out.length; i++) {
            out[i] = xs.get(i);
        }
        return out;
    }

    /** As the private recordPredicatePattern of {@link RETEEngine}, after the same normalization of the object. */
    private void recordPattern(Node predicate, Node object) {
        if (object.isVariable() || Functor.isFunctor(object)) {
            object = Node.ANY;
        }
        if (predicatePatterns.contains(predicate, Node.ANY)) {
            return;
        }
        if (object.equals(Node.ANY)) {
            predicatePatterns.remove(predicate);
            predicatePatterns.put(predicate, object);
        } else {
            predicatePatterns.put(predicate, object);
        }
    }

    /** As {@link RETEEngine#runAll()}, with the indexed injection. */
    @Override
    public void runAll() {
        while (true) {
            boolean isAdd = false;
            Triple next = nextDeleteTriple();
            if (next == null) {
                next = nextAddTriple();
                isAdd = true;
            }
            if (next == null) {
                if (conflictSet.isEmpty()) {
                    return;
                }
                conflictSet.fireOne();
            } else {
                inject(next, isAdd);
            }
        }
    }

    private void inject(Triple t, boolean isAdd) {
        fire(dispatch.get(t.getPredicate()), t, isAdd);
        fire(anyPredicate, t, isAdd);
    }

    /** Fires the filters of d that can match t, in the order in which the network was compiled. */
    private void fire(Dispatch d, Triple t, boolean isAdd) {
        if (d == null) {
            return;
        }
        Node o = t.getObject();
        int[] a = o.isURI() ? d.byObject.get(o) : null;
        int[] b = d.others;
        if (a == null) {
            for (int position : b) {
                filters[position].fire(t, isAdd);
            }
            return;
        }
        int i = 0;
        int j = 0;
        while (i < a.length || j < b.length) {
            int position = j == b.length || (i < a.length && a[i] < b[j]) ? a[i++] : b[j++];
            filters[position].fire(t, isAdd);
        }
    }

    /** The filters that a triple reaches, as positions in the order of compilation; for the tests. */
    int[] reached(Triple t) {
        List<Integer> out = new ArrayList<>();
        for (Dispatch d : Arrays.asList(dispatch.get(t.getPredicate()), anyPredicate)) {
            if (d == null) {
                continue;
            }
            int[] a = t.getObject().isURI() ? d.byObject.getOrDefault(t.getObject(), new int[0]) : new int[0];
            int i = 0;
            int j = 0;
            while (i < a.length || j < d.others.length) {
                out.add(j == d.others.length || (i < a.length && a[i] < d.others[j]) ? a[i++] : d.others[j++]);
            }
        }
        return ints(out);
    }
}
