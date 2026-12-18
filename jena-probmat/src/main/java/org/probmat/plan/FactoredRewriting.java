package org.probmat.plan;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;
import java.util.function.ToDoubleFunction;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.probmat.prob.EvaluationDeadline;
import org.probmat.prob.NotComputed;
import org.probmat.prob.Probability;

/** Finite rewritings as factored expressions, evaluated only when their factors use disjoint events. */
public final class FactoredRewriting {
    private enum Kind { ZERO, ONE, VAR, AND, OR }
    private record Expr(Kind kind, Triple variable, Set<Expr> children, Set<Triple> support) {}
    public record Result(OptionalDouble probability, long matches, long nodes) {}
    private static final Expr ZERO = new Expr(Kind.ZERO, null, Set.of(), Set.of());
    private static final Expr ONE = new Expr(Kind.ONE, null, Set.of(), Set.of());
    private final Graph asserted;
    private final String namespace;
    private final ToDoubleFunction<Triple> probability;
    private final long limit;
    private long matches;
    private long nodes;

    private FactoredRewriting(Graph asserted, String namespace, ToDoubleFunction<Triple> probability, long limit) {
        this.asserted = asserted;
        this.namespace = namespace;
        this.probability = probability;
        this.limit = limit;
    }

    public static Result evaluate(List<List<PlanSet.Atom>> ucq, String namespace, Node a, Node c,
                                  Graph asserted, ToDoubleFunction<Triple> probability, long limit) {
        FactoredRewriting evaluator = new FactoredRewriting(asserted, namespace, probability, limit);
        Map<String, Node> env = new HashMap<>();
        env.put("#a", a);
        if (c != null) env.put("#c", c);
        try {
            List<Expr> branches = new ArrayList<>();
            for (List<PlanSet.Atom> cq : ucq) branches.add(evaluator.match(cq, env));
            Expr root = evaluator.combine(Kind.OR, branches);
            return new Result(evaluator.value(root), evaluator.matches, evaluator.nodes);
        } catch (NotComputed limitReached) {
            return new Result(OptionalDouble.empty(), evaluator.matches, evaluator.nodes);
        }
    }

    private Expr match(List<PlanSet.Atom> atoms, Map<String, Node> env) {
        EvaluationDeadline.check();
        if (++nodes > limit) throw new NotComputed("factored rewriting exceeds its work limit");
        if (atoms.isEmpty()) return ONE;
        List<List<PlanSet.Atom>> components = components(atoms, env.keySet());
        if (components.size() > 1) {
            List<Expr> factors = new ArrayList<>();
            for (List<PlanSet.Atom> component : components) {
                Expr factor = match(component, env);
                if (factor.equals(ZERO)) return ZERO;
                factors.add(factor);
            }
            return combine(Kind.AND, factors);
        }
        PlanSet.Atom atom = atoms.stream().max(java.util.Comparator.comparingLong(
                x -> x.terms().stream().filter(env::containsKey).count())).orElseThrow();
        List<PlanSet.Atom> rest = new ArrayList<>(atoms);
        rest.remove(atom);
        List<String> terms = atom.terms();
        Node relation = NodeFactory.createURI(org.probmat.planner.RuleModel.iri(namespace, atom.relation()));
        Node subject = env.getOrDefault(terms.get(0), Node.ANY);
        ExtendedIterator<Triple> found = terms.size() == 1 ? asserted.find(subject, RDF.type.asNode(), relation)
                : asserted.find(subject, relation, env.getOrDefault(terms.get(1), Node.ANY));
        List<Expr> alternatives = new ArrayList<>();
        try {
            while (found.hasNext()) {
                EvaluationDeadline.check();
                if (++matches > limit) throw new NotComputed("factored rewriting exceeds its match limit");
                Triple fact = found.next();
                Map<String, Node> next = new HashMap<>(env);
                Node[] values = terms.size() == 1 ? new Node[] {fact.getSubject()}
                        : new Node[] {fact.getSubject(), fact.getObject()};
                boolean compatible = true;
                for (int i = 0; i < terms.size(); i++) {
                    String term = terms.get(i);
                    if (!next.containsKey(term) && !term.startsWith("?")) {
                        throw new IllegalArgumentException("Unbound constant " + term);
                    }
                    Node previous = next.putIfAbsent(term, values[i]);
                    compatible &= previous == null || previous.equals(values[i]);
                }
                if (!compatible) continue;
                double p = probability.applyAsDouble(fact);
                if (p == 0.0) continue;
                Expr leaf = p == 1.0 ? ONE : new Expr(Kind.VAR, fact, Set.of(), Set.of(fact));
                alternatives.add(combine(Kind.AND, List.of(leaf, match(rest, next))));
            }
        } finally {
            found.close();
        }
        return combine(Kind.OR, alternatives);
    }

    private Expr combine(Kind kind, List<Expr> input) {
        EvaluationDeadline.check();
        if (++nodes > limit) throw new NotComputed("factored rewriting exceeds its expression limit");
        Expr identity = kind == Kind.AND ? ONE : ZERO;
        Expr absorbing = kind == Kind.AND ? ZERO : ONE;
        Set<Expr> children = new LinkedHashSet<>();
        for (Expr expression : input) {
            if (expression.equals(absorbing)) return absorbing;
            if (expression.equals(identity)) continue;
            if (expression.kind() == kind) children.addAll(expression.children());
            else children.add(expression);
        }
        if (children.isEmpty()) return identity;
        if (children.size() == 1) return children.iterator().next();
        if (kind == Kind.OR) {
            Set<Expr> common = null;
            for (Expr child : children) {
                Set<Expr> factors = child.kind() == Kind.AND ? child.children() : Set.of(child);
                if (common == null) common = new LinkedHashSet<>(factors);
                else common.retainAll(factors);
            }
            if (!common.isEmpty()) {
                List<Expr> residuals = new ArrayList<>();
                for (Expr child : children) {
                    Set<Expr> factors = new LinkedHashSet<>(child.kind() == Kind.AND ? child.children() : Set.of(child));
                    factors.removeAll(common);
                    residuals.add(combine(Kind.AND, new ArrayList<>(factors)));
                }
                List<Expr> factors = new ArrayList<>(common);
                factors.add(combine(Kind.OR, residuals));
                return combine(Kind.AND, factors);
            }
        }
        Set<Triple> support = new LinkedHashSet<>();
        children.forEach(child -> support.addAll(child.support()));
        return new Expr(kind, null, java.util.Collections.unmodifiableSet(children),
                java.util.Collections.unmodifiableSet(support));
    }

    private OptionalDouble value(Expr expression) {
        EvaluationDeadline.check();
        if (expression.kind() == Kind.ZERO) return OptionalDouble.of(0.0);
        if (expression.kind() == Kind.ONE) return OptionalDouble.of(1.0);
        if (expression.kind() == Kind.VAR) return OptionalDouble.of(probability.applyAsDouble(expression.variable()));
        Set<Triple> used = new LinkedHashSet<>();
        double result = expression.kind() == Kind.AND ? 1.0 : 0.0;
        for (Expr child : expression.children()) {
            if (child.support().stream().anyMatch(used::contains)) return OptionalDouble.empty();
            used.addAll(child.support());
            OptionalDouble p = value(child);
            if (p.isEmpty()) return p;
            result = expression.kind() == Kind.AND ? result * p.getAsDouble() : Probability.union(result, p.getAsDouble());
        }
        return OptionalDouble.of(result);
    }

    /** Split existentially independent joins before enumerating their Cartesian product. */
    private static List<List<PlanSet.Atom>> components(List<PlanSet.Atom> atoms, Set<String> bound) {
        List<List<PlanSet.Atom>> groups = new ArrayList<>();
        List<Set<String>> variables = new ArrayList<>();
        for (PlanSet.Atom atom : atoms) {
            Set<String> free = new LinkedHashSet<>(atom.terms());
            free.removeAll(bound);
            List<PlanSet.Atom> group = new ArrayList<>(List.of(atom));
            for (int i = groups.size() - 1; i >= 0; i--) {
                if (variables.get(i).stream().anyMatch(free::contains)) {
                    group.addAll(groups.remove(i));
                    free.addAll(variables.remove(i));
                }
            }
            groups.add(group);
            variables.add(free);
        }
        return groups;
    }
}
