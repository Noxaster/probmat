package org.probmat.engine;

import java.util.HashMap;
import java.util.HashSet;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.TriplePattern;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.closure.TransitiveMaterializer;
import org.probmat.closure.TwoTerminal;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.prob.NotComputed;

/** Keep edge proofs separate from reachability and expand only requested dependencies. */
final class ClosureProofs {
    private final Map<Node, Map<Node, Node>> components = new HashMap<>();
    private final Map<Node, Node> predicates = new HashMap<>();
    private final Map<Node, Node> bases = new HashMap<>();
    private final Map<Node, Node> original = new HashMap<>();
    private final Set<Node> symmetric = new HashSet<>();
    private final Map<Node, Map<Node, Set<Node>>> edges = new HashMap<>();
    private final Map<Node, SymmetricGraph> graphs = new HashMap<>();
    private final Map<Node, Rule> rules = new LinkedHashMap<>();
    private final long maxWork = Long.getLong("probmat.closureProofMaxWork", 5_000_000L);
    private final int maxProofs = LineageRecorder.configuredProofLimit();
    private Graph materialized;

    ClosureProofs(List<Rule> source, AnnotatedGraph input) {
        if (maxWork <= 0 || maxProofs <= 0) throw new IllegalArgumentException("Proof limits must be positive");
        for (Rule rule : source) {
            Node p = TransitiveMaterializer.symmetryOf(rule);
            if (p != null) symmetric.add(p);
        }
        Set<Rule> ordinary = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap<>());
        ordinary.addAll(TransitiveMaterializer.split(source).others());
        for (Rule rule : source) if (!ordinary.contains(rule)) {
            Node p = ((TriplePattern)rule.getHeadElement(0)).getPredicate();
            rules.putIfAbsent(p, rule);
            predicates.put(p, NodeFactory.createURI("urn:probmat:internal:closure:"
                    + java.util.HexFormat.of().formatHex(p.getURI().getBytes(java.nio.charset.StandardCharsets.UTF_8))));
            bases.put(p, NodeFactory.createURI("urn:probmat:internal:edge:"
                    + java.util.HexFormat.of().formatHex(p.getURI().getBytes(java.nio.charset.StandardCharsets.UTF_8))));
            original.put(predicates.get(p), p);
            Map<Node, Node> parent = components.computeIfAbsent(p, k -> new HashMap<>());
            input.asserted().find(Node.ANY, p, Node.ANY).forEachRemaining(t -> {
                Triple reverse = Triple.create(t.getObject(), p, t.getSubject());
                if (input.isCertain(t) && input.isAsserted(reverse) && input.isCertain(reverse)) {
                    Node a = root(parent, t.getSubject()), b = root(parent, t.getObject());
                    if (a.toString().compareTo(b.toString()) < 0) parent.put(b, a); else parent.put(a, b);
                }
            });
        }
    }

    private static Node root(Map<Node, Node> parent, Node node) {
        Node p = parent.get(node);
        if (p == null || p.equals(node)) return node;
        Node result = root(parent, p);
        parent.put(node, result);
        return result;
    }

    Triple normalize(Triple triple) {
        Node p = triple.getPredicate();
        Map<Node, Node> parent = components.get(p);
        return parent == null ? triple : pair(root(parent, triple.getSubject()), p, root(parent, triple.getObject()), false);
    }

    Triple normalizeHead(Triple triple) {
        Node p = triple.getPredicate();
        Map<Node, Node> parent = components.get(p);
        return parent == null ? triple : pair(root(parent, triple.getSubject()), p, root(parent, triple.getObject()), true);
    }

    private Triple pair(Node s, Node p, Node o, boolean base) {
        if (base && symmetric.contains(p) && s.toString().compareTo(o.toString()) > 0) {
            Node swap = s;
            s = o;
            o = swap;
        }
        return Triple.create(s, base ? bases.get(p) : predicates.get(p), o);
    }

    boolean handlesSymmetry(Rule rule) {
        return rules.containsKey(TransitiveMaterializer.symmetryOf(rule));
    }

    void seed(LineageRecorder recorder, AnnotatedGraph input) {
        for (var entry : rules.entrySet()) input.asserted().find(Node.ANY, entry.getKey(), Node.ANY).forEachRemaining(t ->
                recorder.addProof(entry.getValue(), normalizeHead(t), input.isCertain(t) ? List.of() : List.of(t)));
    }

    void finish(LineageRecorder recorder, Graph materialized) {
        this.materialized = materialized;
        recorder.freeze();
        Map<Node, Node> byBase = new HashMap<>();
        bases.forEach((p, base) -> byBase.put(base, p));
        for (int id = 0; id < recorder.dictionary().size(); id++) {
            Triple t = recorder.dictionary().triple(id);
            Node p = byBase.get(t.getPredicate());
            if (p == null || recorder.log().derivationCount(id) == 0) continue;
            Map<Node, Set<Node>> out = edges.computeIfAbsent(p, k -> new HashMap<>());
            out.computeIfAbsent(t.getSubject(), k -> new HashSet<>()).add(t.getObject());
            if (symmetric.contains(p)) {
                out.computeIfAbsent(t.getObject(), k -> new HashSet<>()).add(t.getSubject());
            }
        }
    }

    LineageRecorder forTargets(LineageRecorder recorded, Collection<Triple> targets,
                               java.util.function.Predicate<Triple> certain) {
        LineageRecorder selected = new LineageRecorder(LineageScope.all());
        ArrayDeque<Triple> pending = new ArrayDeque<>(targets);
        Set<Triple> seen = new HashSet<>();
        long work = 0;
        while (!pending.isEmpty()) {
            org.probmat.prob.EvaluationDeadline.check();
            Triple head = pending.removeFirst();
            if (!seen.add(head)) continue;
            selected.dictionary().id(head);
            if (certain.test(head)) continue;
            int id = recorded.dictionary().lookup(head);
            for (int k = 0; id >= 0 && k < recorded.log().derivationCount(id); k++) {
                if (++work > maxWork) throw new NotComputed("Requested proof expansion exceeds " + maxWork + " candidates");
                int pos = recorded.log().derivation(id, k);
                List<Triple> body = new ArrayList<>();
                for (int i = 0; i < recorded.log().bodyLengthAt(pos); i++) {
                    body.add(recorded.dictionary().triple(recorded.log().bodyAt(pos, i)));
                }
                add(selected, recorded.rule(recorded.log().ruleAt(pos)), head, body, pending);
            }
            Node p = original.get(head.getPredicate());
            if (p == null) continue;
            Node s = head.getSubject(), target = head.getObject();
            Rule rule = rules.get(p);
            Triple direct = pair(s, p, target, true);
            int directId = recorded.dictionary().lookup(direct);
            if (directId >= 0 && recorded.log().derivationCount(directId) > 0) {
                add(selected, rule, head, List.of(direct), pending);
            }
            Iterable<Node> nextNodes = edges.getOrDefault(p, Map.of()).getOrDefault(s, Set.of());
            if (symmetric.contains(p) && !s.equals(target)) {
                nextNodes = graphs.computeIfAbsent(p, SymmetricGraph::new).towards(s, target);
            }
            for (Node next : nextNodes) {
                if (++work > maxWork) throw new NotComputed("Requested closure expansion exceeds " + maxWork + " candidates");
                if (symmetric.contains(p) && s.equals(target)) {
                    // Either direction of one incident edge gives a nonempty return path.
                    if (!next.equals(s)) add(selected, rule, head, List.of(pair(s, p, next, true)), pending);
                    continue;
                }
                if (next.equals(s) || next.equals(target) || !materialized.contains(next, p, target)) continue;
                Triple tail = pair(next, p, target, false);
                add(selected, rule, head, List.of(pair(s, p, next, true), tail), pending);
            }
        }
        selected.freeze();
        return selected;
    }

    /** Discard branches that can only add a removable detour to a requested path. */
    private final class SymmetricGraph {
        private final Node predicate;
        private final Map<Node, Integer> vertices = new HashMap<>();
        private final Map<Triple, Integer> edgeIds = new HashMap<>();
        private final TwoTerminal structure;

        SymmetricGraph(Node predicate) {
            this.predicate = predicate;
            Map<Node, Set<Node>> adjacency = edges.getOrDefault(predicate, Map.of());
            for (Node node : adjacency.keySet()) vertices.put(node, vertices.size());
            List<int[]> pairs = new ArrayList<>();
            adjacency.forEach((s, neighbors) -> {
                for (Node t : neighbors) if (vertices.get(s) < vertices.get(t)) {
                    edgeIds.put(pair(s, predicate, t, true), pairs.size());
                    pairs.add(new int[] {vertices.get(s), vertices.get(t)});
                }
            });
            structure = new TwoTerminal(vertices.size(), pairs.toArray(new int[0][]), false);
        }

        List<Node> towards(Node s, Node target) {
            if (!vertices.containsKey(s) || !vertices.containsKey(target)) return List.of();
            var selected = structure.edgesOnPath(vertices.get(s), vertices.get(target));
            List<Node> next = new ArrayList<>();
            for (Node node : edges.get(predicate).get(s)) {
                Integer id = edgeIds.get(pair(s, predicate, node, true));
                if (id != null && selected.get(id)) next.add(node);
            }
            return next;
        }
    }

    private void add(LineageRecorder selected, Rule rule, Triple head, List<Triple> body,
                     ArrayDeque<Triple> pending) {
        if (body.contains(head)) return;
        if (selected.log().firingCount() >= maxProofs) throw new NotComputed("Requested proof limit exceeds " + maxProofs);
        selected.addProof(rule, head, body);
        pending.addAll(body);
    }
}
