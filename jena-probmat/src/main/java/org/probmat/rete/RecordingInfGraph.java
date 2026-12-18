package org.probmat.rete;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.Finder;
import org.apache.jena.reasoner.Reasoner;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.BindingEnvironment;
import org.apache.jena.reasoner.rulesys.ClauseEntry;
import org.apache.jena.reasoner.rulesys.Functor;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.RETERuleInfGraph;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.reasoner.rulesys.RuleContext;
import org.apache.jena.reasoner.rulesys.builtins.BaseBuiltin;
import org.apache.jena.reasoner.rulesys.impl.RETEEngine;
import org.apache.jena.shared.AddDeniedException;
import org.apache.jena.shared.DeleteDeniedException;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.util.iterator.WrappedIterator;
import org.probmat.io.ReadOnlyGraph;

/**
 * Forward RETE materialization on stock Jena that reports every rule firing and accepts deductions computed outside
 * the rules.
 * <p>
 * With a listener, each rule gets one more body clause, the builtin {@code probmatFiring()}. RETE evaluates body
 * builtins at the terminal node, for every complete match of the body, before the conflict set checks whether the
 * conclusion is new ({@code RETERuleContext.shouldFire}). The builtin therefore sees every firing, also those whose
 * conclusion already holds, and passes it to the listener with the rule as given.
 * <p>
 * {@link #addDeductions} hands triples to the engine through {@code RETEEngine.addTriple(t, true)} and
 * {@code runAll()}: they go to the deductions graph and trigger the rules that read them.
 * <p>
 * The engine is {@link IndexedReteEngine}, which hands a triple only to the clause filters that can match it and
 * otherwise runs as Jena's RETE engine, firing for firing; -Dprobmat.classHierarchy=false, read when a graph is
 * created, gives Jena's engine itself. Rules passed as left out get no part of the network.
 * <p>
 * Asserted data is an immutable snapshot. Only construction-time deductions may extend it; {@link #seal()} ends
 * construction. Changed inputs require a new graph because recorded firings cannot be retracted or replayed.
 */
public final class RecordingInfGraph extends RETERuleInfGraph {

    private static final String BUILTIN = "probmatFiring";

    /** Reports the firing to the listener of the graph that runs the rule. */
    static final class FiringBuiltin extends BaseBuiltin {
        @Override
        public String getName() {
            return BUILTIN;
        }

        @Override
        public int getArgLength() {
            return 0;
        }

        @Override
        public boolean bodyCall(Node[] args, int length, RuleContext context) {
            if (context.getGraph() instanceof RecordingInfGraph g) {
                g.fire(context);
            }
            return true;
        }
    }

    /** Bound to each added clause directly, so that no other builtin registered under the same name can take its place. */
    private static final FiringBuiltin FIRING = new FiringBuiltin();

    private final FiringListener listener;
    private final Map<Rule, Rule> given;
    private boolean bound;
    private boolean sealed;

    private RecordingInfGraph(Reasoner reasoner, List<Rule> rules, FiringListener listener, Map<Rule, Rule> given) {
        super(reasoner, rules, null);
        this.listener = listener;
        this.given = given;
    }

    /** Whether new graphs run {@link IndexedReteEngine}; set only by the tests, otherwise the system property. */
    static Boolean indexed;

    static boolean indexedEngine() {
        return indexed != null ? indexed : !"false".equals(System.getProperty("probmat.classHierarchy"));
    }

    /** The rule engine, for the tests. */
    org.apache.jena.reasoner.rulesys.impl.FRuleEngineI ruleEngine() {
        return engine;
    }

    @Override
    protected void instantiateRuleEngine(List<Rule> rules) {
        if (rules != null && indexedEngine()) {
            engine = new IndexedReteEngine(this, rules);
        } else {
            super.instantiateRuleEngine(rules);
        }
    }

    /**
     * An unprepared graph over the data, set up as {@link GenericRuleReasoner} sets up forward RETE.
     *
     * @param listener observes every firing, or null
     */
    public static RecordingInfGraph create(List<Rule> rules, Graph data, FiringListener listener) {
        return create(rules, data, listener, Set.of());
    }

    /**
     * As {@link #create(List, Graph, FiringListener)}, with rules that never fire: they get no clause filter, join or
     * terminal in the network, while their patterns still select the data that the engine injects.
     *
     * @param leftOut rules of the list, by identity; needs the indexed engine unless empty
     */
    public static RecordingInfGraph create(List<Rule> rules, Graph data, FiringListener listener, Set<Rule> leftOut) {
        List<Rule> used = rules;
        Map<Rule, Rule> given = new IdentityHashMap<>();
        if (listener != null) {
            used = new ArrayList<>(rules.size());
            for (Rule r : rules) {
                Rule withBuiltin = withBuiltin(r);
                used.add(withBuiltin);
                given.put(withBuiltin, r);
            }
        }
        GenericRuleReasoner reasoner = new GenericRuleReasoner(used);
        reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
        RecordingInfGraph graph = new RecordingInfGraph(reasoner, used, listener, given);
        if (!leftOut.isEmpty()) {
            if (!(graph.engine instanceof IndexedReteEngine indexedEngine)) {
                throw new IllegalStateException("rules can be left out only with the indexed engine");
            }
            Set<Rule> ids = Collections.newSetFromMap(new IdentityHashMap<>());
            ids.addAll(leftOut);
            Set<Rule> out = Collections.newSetFromMap(new IdentityHashMap<>());
            for (Rule r : used) {
                if (ids.contains(given.getOrDefault(r, r))) {
                    out.add(r);
                }
            }
            indexedEngine.leaveOut(out);
        }
        graph.setTraceOn(false);
        graph.setFunctorFiltering(reasoner.filterFunctors);
        graph.setDerivationLogging(false);
        graph.rebind(data);
        return graph;
    }

    static Rule withBuiltin(Rule r) {
        ClauseEntry[] body = Arrays.copyOf(r.getBody(), r.bodyLength() + 1);
        body[r.bodyLength()] = new Functor(BUILTIN, List.of(), FIRING);
        Rule wrapped = new Rule(r.getName(), r.getHead(), body);
        wrapped.setBackward(r.isBackward());
        return wrapped;
    }

    private void fire(RuleContext context) {
        Rule rule = given.getOrDefault(context.getRule(), context.getRule());
        BindingEnvironment env = context.getEnv();
        for (ClauseEntry h : rule.getHead()) {
            if (h instanceof TriplePattern tp) {
                Triple t = env.instantiate(tp);
                listener.onFiring(rule, env, t, !context.contains(t));
            }
        }
    }

    /**
     * Add triples computed outside the rules, for example a transitive closure, as deductions, and run the rules they
     * trigger. They go to the deductions graph, not to the data graph.
     */
    public synchronized void addDeductions(Collection<Triple> triples) {
        requireBuilding();
        prepare();
        RETEEngine rete = (RETEEngine) engine;
        for (Triple t : triples) {
            rete.addTriple(t, true);
        }
        rete.runAll();
    }

    /** Finish construction. Further deductions or graph updates would invalidate recorded results. */
    public synchronized void seal() {
        prepare();
        sealed = true;
    }

    private void requireBuilding() {
        if (sealed) {
            throw new IllegalStateException("materialization is complete; create a new graph for changed inputs");
        }
    }

    @Override
    public synchronized void rebind(Graph data) {
        if (bound) {
            throw new IllegalStateException("create a new graph for changed inputs");
        }
        super.rebind(ReadOnlyGraph.copyOf(data));
        bound = true;
    }

    @Override
    public synchronized void rebind() {
        if (bound) {
            throw new IllegalStateException("create a new graph for changed inputs");
        }
        super.rebind();
    }

    @Override
    public void reset() {
        throw new UnsupportedOperationException("create a new graph to reset recorded derivations");
    }

    @Override
    public void setRuleStore(Object ruleStore) {
        if (bound) {
            throw new IllegalStateException("create a new graph for changed rules");
        }
        super.setRuleStore(ruleStore);
    }

    @Override
    public void setFunctorFiltering(boolean filter) {
        if (bound) {
            throw new IllegalStateException("configure filtering before binding the input");
        }
        super.setFunctorFiltering(filter);
    }

    @Override
    public void performAdd(Triple t) {
        throw new AddDeniedException("asserted data is immutable; use addDeductions during construction");
    }

    @Override
    public void performDelete(Triple t) {
        throw new DeleteDeniedException("recorded derivations do not support retraction");
    }

    @Override
    public void clear() {
        throw new DeleteDeniedException("recorded derivations do not support retraction");
    }

    @Override
    public void remove(Node s, Node p, Node o) {
        throw new DeleteDeniedException("recorded derivations do not support retraction");
    }

    @Override
    public Graph getDeductionsGraph() {
        return ReadOnlyGraph.view(super.getDeductionsGraph());
    }

    @Override
    public Graph getCurrentDeductionsGraph() {
        Graph deductions = super.getCurrentDeductionsGraph();
        return deductions == null ? null : ReadOnlyGraph.view(deductions);
    }

    @Override
    public void addDeduction(Triple t) {
        requireBuilding();
        super.getDeductionsGraph().add(t);
    }

    @Override
    public void silentAdd(Triple t) {
        requireBuilding();
        super.silentAdd(t);
    }

    @Override
    public ExtendedIterator<Triple> findWithContinuation(TriplePattern pattern, Finder continuation) {
        return WrappedIterator.createNoRemove(super.findWithContinuation(pattern, continuation));
    }

    @Override
    public ExtendedIterator<Triple> findDataMatches(Node s, Node p, Node o) {
        return WrappedIterator.createNoRemove(super.findDataMatches(s, p, o));
    }
}
