package org.probmat.plan;

import java.util.HashSet;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;

/** Conservatively excludes lifted rewritings whose atoms can be affected by equality. */
public final class EqualityGuards {
    private EqualityGuards() {}

    public static Set<String> affected(PlanSet plans, Graph graph) {
        Node same = NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs");
        Set<Node> names = new HashSet<>();
        var equalities = graph.find(Node.ANY, same, Node.ANY);
        try {
            while (equalities.hasNext()) {
                var triple = equalities.next();
                if (!triple.getSubject().equals(triple.getObject())) {
                    names.add(triple.getSubject());
                    names.add(triple.getObject());
                }
            }
        } finally { equalities.close(); }
        if (names.isEmpty()) return Set.of();
        Set<String> touched = new HashSet<>();
        var facts = graph.find();
        try {
            while (facts.hasNext()) {
                var triple = facts.next();
                if (names.contains(triple.getSubject()) || names.contains(triple.getPredicate()) || names.contains(triple.getObject())) {
                    var relation = plans.relationOf(triple);
                    if (relation != null) touched.add(relation.name());
                }
            }
        } finally { facts.close(); }
        Set<String> affected = new HashSet<>();
        plans.equalityDependencies().forEach((relation, dependencies) -> {
            if (dependencies.stream().anyMatch(touched::contains)) affected.add(relation);
        });
        return Set.copyOf(affected);
    }
}
