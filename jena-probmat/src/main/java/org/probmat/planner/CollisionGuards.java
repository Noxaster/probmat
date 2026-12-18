package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import org.apache.jena.query.QueryFactory;
import org.probmat.planner.LiftedCompiler.Junction;
import org.probmat.planner.LiftedCompiler.Node;
import org.probmat.planner.LiftedCompiler.Project;
import org.probmat.planner.LiftedCompiler.Shannon;
import org.probmat.planner.LiftedCompiler.Sum;
import org.probmat.planner.LiftedCompiler.Weighted;

/**
 * The data guard of a guarded plan whose projections may leave atoms without their variable (nesting). A projection
 * on a new constant d multiplies the probabilities of its inner query for the individuals that d takes, which is exact
 * when matches through two different individuals share no uncertain fact. For every projection and every two atoms of two copies of its inner query, one with d
 * renamed to y1 and one with d renamed to y2, the guard unifies the two atoms and asks for both copies, the anchors of
 * the enclosing projections and y1 different from y2 and from the constants in scope. Each solution reports the
 * individual a and the shared fact (fs, fp, fo), and {@code Guards} counts a as a violator unless the fact is certain.
 * Unbound variables of the inner query make the guard ask for more than the matches that the plan uses, so the
 * guard can list individuals for which the plan is exact, but no individual for which it is not.
 */
final class CollisionGuards {
    /** The largest number of unified pairs of atoms in one guard. */
    static final int MAX_BRANCHES = 4000;

    private final SparqlRenderer renderer;
    private final Set<String> branches = new LinkedHashSet<>();

    private CollisionGuards(SparqlRenderer renderer) {
        this.renderer = renderer;
    }

    /**
     * The violators query of the plans with their scopes ({@code #a}, or {@code #a} and {@code #c}); null when no two
     * matches through different values of a projected constant can share a fact.
     */
    static String query(SparqlRenderer renderer, List<Node> plans, List<List<String>> scopes) {
        CollisionGuards g = new CollisionGuards(renderer);
        for (int i = 0; i < plans.size(); i++) {
            g.walk(plans.get(i), scopes.get(i), List.of());
        }
        if (g.branches.isEmpty()) {
            return null;
        }
        String q = SparqlRenderer.PREFIXES + "SELECT DISTINCT ?a ?fs ?fp ?fo WHERE { "
                + String.join(" UNION ", g.branches) + " }\n";
        QueryFactory.create(q);
        return q;
    }

    private void walk(Node node, List<String> scope, List<List<Set<Atom>>> context) {
        if (node instanceof Project p) {
            collisions(p, scope, context);
            List<String> inner = new ArrayList<>(scope);
            inner.add(p.variable());
            List<List<Set<Atom>>> deeper = new ArrayList<>(context);
            deeper.add(p.anchors());
            walk(p.child(), inner, deeper);
        } else if (node instanceof Junction j) {
            for (Node c : j.children()) {
                walk(c, scope, context);
            }
        } else if (node instanceof Sum s) {
            for (Weighted w : s.children()) {
                walk(w.child(), scope, context);
            }
        } else if (node instanceof Shannon s) {
            walk(s.hi(), scope, context);
            walk(s.lo(), scope, context);
        }
    }

    private void collisions(Project p, List<String> scope, List<List<Set<Atom>>> context) {
        List<Set<Atom>> inner = p.inner();
        String d = p.variable();
        for (int i = 0; i < inner.size(); i++) {
            for (int j = i; j < inner.size(); j++) {
                Set<Atom> q1 = rename(inner.get(i), d, "g1");
                Set<Atom> q2 = rename(inner.get(j), d, "g2");
                for (Atom a1 : q1) {
                    for (Atom a2 : q2) {
                        if (a1.relation().equals(a2.relation()) && a1.terms().size() == a2.terms().size()) {
                            Map<String, String> u = unify(a1, a2, scope);
                            if (u != null) {
                                branch(q1, q2, a1, u, scope, context);
                            }
                        }
                    }
                }
            }
        }
    }

    /** The CQ with the projected constant d as ?gNy and every variable ?v as ?gN_v. */
    private static Set<Atom> rename(Set<Atom> cq, String d, String copy) {
        return map(cq, t -> t.equals(d) ? "?" + copy + "y" : variable(t) ? "?" + copy + "_" + t.substring(1) : t);
    }

    /**
     * The most general unifier of the two atoms as a map from terms to representatives, or null when it identifies
     * two different constants, a projected variable with a constant, or the two projected variables.
     */
    private static Map<String, String> unify(Atom a1, Atom a2, List<String> scope) {
        Map<String, String> parent = new HashMap<>();
        for (int k = 0; k < a1.terms().size(); k++) {
            String x = find(parent, a1.terms().get(k));
            String y = find(parent, a2.terms().get(k));
            if (x.equals(y)) {
                continue;
            }
            boolean cx = !variable(x);
            boolean cy = !variable(y);
            if (cx && cy) {
                return null;
            }
            if (cx || (!cy && y.compareTo(x) < 0)) {
                parent.put(y, x);
            } else {
                parent.put(x, y);
            }
        }
        String y1 = find(parent, "?g1y");
        String y2 = find(parent, "?g2y");
        if (y1.equals(y2) || !variable(y1) || !variable(y2)) {
            return null;
        }
        Map<String, String> out = new HashMap<>();
        for (String t : parent.keySet()) {
            out.put(t, find(parent, t));
        }
        return out;
    }

    private static String find(Map<String, String> parent, String t) {
        String r = t;
        while (parent.containsKey(r)) {
            r = parent.get(r);
        }
        return r;
    }

    private void branch(Set<Atom> q1, Set<Atom> q2, Atom shared, Map<String, String> u, List<String> scope,
                        List<List<Set<Atom>>> context) {
        if (branches.size() >= MAX_BRANCHES) {
            throw new LiftedCompiler.Unsupported("the data guard exceeds " + MAX_BRANCHES + " branches");
        }
        Set<Atom> atoms = new LinkedHashSet<>();
        for (Atom a : q1) {
            atoms.add(a.map(t -> u.getOrDefault(t, t)));
        }
        for (Atom a : q2) {
            atoms.add(a.map(t -> u.getOrDefault(t, t)));
        }
        StringBuilder b = new StringBuilder("{ ");
        for (List<Set<Atom>> anchors : context) {
            b.append("{ ").append(anchors.stream()
                    .map(c -> "{ " + c.stream().sorted().map(this::pattern).collect(Collectors.joining(" . ")) + " }")
                    .collect(Collectors.joining(" UNION "))).append(" } ");
        }
        b.append(atoms.stream().sorted().map(this::pattern).collect(Collectors.joining(" . ")));
        String y1 = term(u.getOrDefault("?g1y", "?g1y"));
        String y2 = term(u.getOrDefault("?g2y", "?g2y"));
        List<String> filters = new ArrayList<>();
        filters.add("!sameTerm(" + y1 + ", " + y2 + ")");
        for (String s : scope) {
            filters.add("!sameTerm(" + y1 + ", " + term(s) + ")");
            filters.add("!sameTerm(" + y2 + ", " + term(s) + ")");
        }
        b.append(" FILTER(").append(String.join(" && ", filters)).append(")");
        Atom f = shared.map(t -> u.getOrDefault(t, t));
        if (f.terms().size() == 1) {
            b.append(" BIND(").append(term(f.terms().get(0))).append(" AS ?fs) BIND(rdf:type AS ?fp) BIND(")
                    .append(renderer.iri(f.relation())).append(" AS ?fo)");
        } else {
            b.append(" BIND(").append(term(f.terms().get(0))).append(" AS ?fs) BIND(")
                    .append(renderer.iri(f.relation())).append(" AS ?fp) BIND(")
                    .append(term(f.terms().get(1))).append(" AS ?fo)");
        }
        branches.add(b.append(" }").toString());
    }

    private String pattern(Atom atom) {
        return atom.terms().size() == 1 ? term(atom.terms().get(0)) + " rdf:type " + renderer.iri(atom.relation())
                : term(atom.terms().get(0)) + " " + renderer.iri(atom.relation()) + " " + term(atom.terms().get(1));
    }

    /** A placeholder constant {@code #x} as the SPARQL variable {@code ?x}; variables as they are. */
    private static String term(String t) {
        return variable(t) ? t : "?" + t.substring(1);
    }
}
