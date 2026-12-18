package org.probmat.lineage;

import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.BindingEnvironment;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.rete.FiringListener;

/**
 * Records the rule firings whose head lies in a {@link LineageScope}.
 * Firings outside the scope return after one lookup and allocate nothing.
 */
public final class LineageRecorder implements FiringListener {
    private final LineageScope scope;
    private final TripleDictionary dictionary = new TripleDictionary();
    private final DerivationLog log = new DerivationLog();
    private final Map<Rule, Integer> ruleIds = new IdentityHashMap<>();
    private final List<Rule> rules = new ArrayList<>();
    private int[] bodyBuffer = new int[8];
    private long observed;
    private final java.util.function.Function<Triple, Triple> normalize;
    private final java.util.function.Function<Triple, Triple> normalizeHead;
    private final java.util.function.Predicate<Triple> certain;
    private final java.util.Set<List<Integer>> proofs;
    private final int maxProofs = configuredProofLimit();

    public static int configuredProofLimit() {
        return Integer.getInteger("probmat.recordMaxProofs", 2_000_000);
    }

    public LineageRecorder(LineageScope scope) {
        this(scope, java.util.function.Function.identity(), t -> false, false);
    }

    public LineageRecorder(LineageScope scope, java.util.function.Function<Triple, Triple> normalize,
                           java.util.function.Predicate<Triple> certain, boolean deduplicate) {
        this(scope, normalize, normalize, certain, deduplicate);
    }

    public LineageRecorder(LineageScope scope, java.util.function.Function<Triple, Triple> normalize,
                           java.util.function.Function<Triple, Triple> normalizeHead,
                           java.util.function.Predicate<Triple> certain, boolean deduplicate) {
        this.scope = scope;
        this.normalize = normalize;
        this.normalizeHead = normalizeHead;
        this.certain = certain;
        this.proofs = deduplicate ? new java.util.HashSet<>() : null;
        if (maxProofs <= 0) throw new IllegalArgumentException("recordMaxProofs must be positive");
    }

    @Override
    public void onFiring(Rule rule, BindingEnvironment env, Triple head, boolean fresh) {
        observed++;
        if (!scope.covers(head)) {
            return;
        }
        if (proofs != null) {
            if (certain.test(head)) return;
            List<Triple> body = new ArrayList<>();
            for (int i = 0; i < rule.bodyLength(); i++) if (rule.getBodyElement(i) instanceof TriplePattern tp) {
                Triple t = env.instantiate(tp);
                if (!certain.test(t)) body.add(normalize.apply(t));
            }
            if (body.contains(normalize.apply(head))) return;
            addProof(rule, normalizeHead.apply(head), body);
            return;
        }
        int n = 0;
        for (int i = 0; i < rule.bodyLength(); i++) {
            Object clause = rule.getBodyElement(i);
            if (clause instanceof TriplePattern tp) {
                if (n == bodyBuffer.length) {
                    bodyBuffer = java.util.Arrays.copyOf(bodyBuffer, 2 * n);
                }
                bodyBuffer[n++] = dictionary.id(env.instantiate(tp));
            }
        }
        log.append(dictionary.id(head), ruleId(rule), bodyBuffer, n);
    }

    /** Add a proof already expressed over canonical closure pairs and original input events. */
    public void addProof(Rule rule, Triple head, List<Triple> body) {
        if (body.contains(head)) return;
        int h = dictionary.id(head);
        int[] ids = body.stream().mapToInt(dictionary::id).distinct().sorted().toArray();
        if (proofs != null) {
            List<Integer> key = new ArrayList<>(ids.length + 1);
            key.add(h);
            for (int id : ids) key.add(id);
            if (!proofs.add(key)) return;
            if (proofs.size() > maxProofs) throw org.probmat.prob.NotComputed.recordedProofLimit(maxProofs);
        }
        log.append(h, ruleId(rule), ids, ids.length);
    }

    /**
     * The classes of the scope. The firings into the other classes are not recorded, and a materializer may skip some
     * of them, which {@link #observedFirings()} then does not count.
     */
    @Override
    public boolean observesClass(Node c) {
        return scope.coversClass(c);
    }

    private int ruleId(Rule rule) {
        Integer id = ruleIds.get(rule);
        if (id == null) {
            id = rules.size();
            ruleIds.put(rule, id);
            rules.add(rule);
        }
        return id;
    }

    /** Finish recording and build the head index. */
    public void freeze() {
        log.freeze(dictionary.size());
    }

    public TripleDictionary dictionary() {
        return dictionary;
    }

    public DerivationLog log() {
        return log;
    }

    public Rule rule(int id) {
        return rules.get(id);
    }

    /** The number of firings the engine reported, recorded or not. */
    public long observedFirings() {
        return observed;
    }
}
