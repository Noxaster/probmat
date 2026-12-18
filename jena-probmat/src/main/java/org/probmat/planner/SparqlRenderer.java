package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;
import static org.probmat.planner.LiftedCompiler.*;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

/** Renders lifted plans as SPARQL queries for the ARQ probability evaluator. */
final class SparqlRenderer {
    static final String PREFIXES = "PREFIX pm: <http://ex.org/probmat#>\nPREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n";
    private final String namespace;
    private int next;
    private int depth;
    SparqlRenderer(String namespace) { this.namespace = namespace; }
    private String fresh(String prefix) { return "?" + prefix + ++next; }
    private String term(String t) { return "?" + t.substring(1); }
    String iri(String relation) { return "<" + RuleModel.iri(namespace, relation) + ">"; }
    private String pattern(Atom atom) {
        return atom.terms().size() == 1 ? term(atom.terms().get(0)) + " rdf:type " + iri(atom.relation())
                : term(atom.terms().get(0)) + " " + iri(atom.relation()) + " " + term(atom.terms().get(1));
    }
    private String union(List<Set<Atom>> queries) {
        return queries.stream().map(c -> "{ " + c.stream().sorted().map(this::pattern).collect(Collectors.joining(" . ")) + " }").collect(Collectors.joining(" UNION "));
    }
    private record Rendered(List<String> patterns, String expression) {}
    private Rendered render(Node node, List<String> scope, String driver) {
        if (node instanceof Constant c) return new Rendered(List.of(), c.value() + ".0");
        if (node instanceof Fact f) {
            String v = fresh("f");
            return new Rendered(List.of("OPTIONAL { << " + pattern(f.atom()) + " >> pm:prob " + v + " }"), "COALESCE(" + v + ", 0.0)");
        }
        if (node instanceof Junction j) {
            List<String> patterns = new ArrayList<>(), expressions = new ArrayList<>();
            for (Node child : j.children()) {
                Rendered r = render(child, scope, driver); patterns.addAll(r.patterns); expressions.add(r.expression);
            }
            if (j.kind().equals("and")) return new Rendered(patterns, "(" + expressions.stream().map(e -> "(" + e + ")").collect(Collectors.joining(" * ")) + ")");
            String acc = "0.0";
            for (String e : expressions) {
                String v = fresh("or");
                patterns.add("BIND((" + acc + " + (1.0 - " + acc + ") * (" + e + ")) AS " + v + ")");
                acc = v;
            }
            return new Rendered(patterns, acc);
        }
        if (node instanceof Sum sum) {
            List<String> patterns = new ArrayList<>(), expressions = new ArrayList<>();
            for (Weighted w : sum.children()) {
                Rendered r = render(w.child(), scope, driver); patterns.addAll(r.patterns);
                expressions.add("(" + w.coefficient() + ") * (" + r.expression + ")");
            }
            return new Rendered(patterns, "(" + String.join(" + ", expressions) + ")");
        }
        if (node instanceof Shannon s) {
            Rendered g = render(new Fact(s.atom()), scope, driver), hi = render(s.hi(), scope, driver), lo = render(s.lo(), scope, driver);
            List<String> patterns = new ArrayList<>(g.patterns); patterns.addAll(hi.patterns); patterns.addAll(lo.patterns);
            return new Rendered(patterns, "((" + g.expression + ") * (" + hi.expression + ") + (1.0 - " + g.expression + ") * (" + lo.expression + "))");
        }
        Project p = (Project)node;
        String variables = scope.stream().map(this::term).collect(Collectors.joining(" "));
        String d = term(p.variable());
        String filter = scope.stream().map(s -> "!sameTerm(" + d + ", " + term(s) + ")").collect(Collectors.joining(" && "));
        boolean bound = p.anchors().stream().allMatch(a -> a.stream().flatMap(x -> x.terms().stream()).collect(Collectors.toSet()).containsAll(scope));
        String chain = depth > 0 || !bound ? driver : "";
        String inner = "{ SELECT DISTINCT " + variables + " " + d + " WHERE { " + chain + " " + union(p.anchors()) + " FILTER(" + filter + ") } }";
        List<String> nextScope = new ArrayList<>(scope); nextScope.add(p.variable());
        depth++;
        Rendered child = render(p.child(), nextScope, inner);
        depth--;
        String g = fresh("g"), c = fresh("c");
        String aggregate = "IF(SUM(IF(" + c + " >= 1.0, 1, 0)) > 0, 1.0, pm:oneMinusExp(SUM(IF(" + c + " < 1.0, pm:log1m(" + c + "), 0.0))))";
        String subquery = "OPTIONAL { SELECT " + variables + " (" + aggregate + " AS " + g + ") WHERE { " + inner + " " + String.join(" ", child.patterns)
                + " BIND(" + child.expression + " AS " + c + ") } GROUP BY " + variables + " }";
        return new Rendered(List.of(subquery), "COALESCE(" + g + ", 0.0)");
    }
    private String part(List<Set<Atom>> queries, Node node, List<String> scope, boolean distinct) {
        String variables = scope.stream().map(this::term).collect(Collectors.joining(" "));
        String driver = "{ SELECT DISTINCT " + variables + " WHERE { " + union(queries) + (distinct ? " FILTER(!sameTerm(?a, ?c))" : "") + " } }";
        Rendered r = render(node, scope, driver);
        return "SELECT " + variables + " ?p WHERE {\n  " + driver + "\n  " + String.join("\n  ", r.patterns) + "\n  BIND(" + r.expression + " AS ?p)\n}";
    }
    String query(List<Set<Atom>> queries, Node plan, int arity, List<Set<Atom>> equalQueries, Node equalPlan) {
        if (arity == 1) return PREFIXES + part(queries, plan, List.of("#a"), false) + "\n";
        return PREFIXES + "SELECT ?a ?c ?p WHERE {\n { " + part(queries, plan, List.of("#a", "#c"), true)
                + " }\n UNION\n { SELECT ?a (?a AS ?c) ?p WHERE { { " + part(equalQueries, equalPlan, List.of("#a"), false) + " } } }\n}\n";
    }
}
