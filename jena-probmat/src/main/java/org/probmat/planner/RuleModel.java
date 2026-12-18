package org.probmat.planner;

import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonString;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.reasoner.rulesys.Rule;

/** Immutable rule and query values shared by translation and planning. */
public final class RuleModel {
    public static final String BOT = "Bot";
    public static final String RDF_TYPE = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
    public static final String OWL_NS = "http://www.w3.org/2002/07/owl#";
    public static final String SAME = OWL_NS + "sameAs";
    public static final String DIFFERENT = OWL_NS + "differentFrom";
    /** Suffix of the class when one IRI names both a class and a property (punning); no IRI contains a space. */
    public static final String CLASS_PUN = " (class)";
    public static String iri(String namespace, String relation) {
        if (relation.endsWith(CLASS_PUN)) relation = relation.substring(0, relation.length() - CLASS_PUN.length());
        return relation.contains(":") ? relation : namespace + relation;
    }
    public static String relationName(String namespace, String iri) {
        String local = iri.startsWith(namespace) ? iri.substring(namespace.length()) : iri;
        return local.contains(":") ? iri : local;
    }

    static String constant(org.apache.jena.graph.Node node) {
        if (node.isURI()) return "#" + node.getURI();
        if (!node.isLiteral()) throw new IllegalArgumentException("Unsupported constant: " + node);
        return "#literal:" + java.util.Base64.getUrlEncoder().withoutPadding().encodeToString(
                org.apache.jena.riot.out.NodeFmtLib.strNT(node).getBytes(java.nio.charset.StandardCharsets.UTF_8));
    }

    static org.apache.jena.graph.Node constantNode(String term) {
        if (term.startsWith("#literal:")) return org.apache.jena.sparql.util.NodeFactoryExtra.parseNode(
                new String(java.util.Base64.getUrlDecoder().decode(term.substring(9)), java.nio.charset.StandardCharsets.UTF_8));
        return org.apache.jena.graph.NodeFactory.createURI(term.substring(1));
    }

    private RuleModel() {}

    public record Atom(String relation, List<String> terms) implements Comparable<Atom> {
        public Atom { terms = List.copyOf(terms); }
        public Atom(String relation, String... terms) { this(relation, List.of(terms)); }
        public Atom map(Function<String, String> f) { return new Atom(relation, terms.stream().map(f).toList()); }
        public Object json() { return List.of(relation, terms); }
        @Override public int compareTo(Atom other) {
            int c = relation.compareTo(other.relation);
            return c != 0 ? c : terms.toString().compareTo(other.terms.toString());
        }
    }

    public record RuleSpec(List<Atom> body, Atom head) {
        public RuleSpec { body = List.copyOf(body); }
        public Object json() { return object("body", body.stream().map(Atom::json).toList(), "head", head.json()); }
    }

    public record Ontology(String namespace, List<RuleSpec> rules, Map<String, Integer> arities,
                           List<org.apache.jena.graph.Triple> background, boolean fullLineage) {
        public Ontology(String namespace, List<RuleSpec> rules, Map<String, Integer> arities) {
            this(namespace, rules, arities, List.of(), false);
        }
        public Ontology {
            rules = List.copyOf(rules);
            background = List.copyOf(background);
            arities = java.util.Collections.unmodifiableMap(new java.util.TreeMap<>(arities));
        }
        public List<Rule> jenaRules() {
            org.probmat.rete.OwlRlBuiltins.register();
            return Rule.parseRules(jenaText());
        }
        public String jenaText() {
            StringBuilder text = new StringBuilder();
            for (int i = 0; i < rules.size(); i++) {
                RuleSpec r = rules.get(i);
                List<String> literals = new java.util.ArrayList<>();
                text.append("[r").append(i).append(": ");
                // The RETE engine joins the body left to right on the variables bound so far, so a pattern that shares
                // none with the patterns before it is a cross product: the body is written in join order.
                joinOrder(r.body).forEach(a -> text.append(triple(a, literals)).append(' '));
                String head = triple(r.head, literals);
                literals.forEach(binding -> text.append(binding).append(' '));
                text.append("-> ").append(head).append("]\n");
            }
            return text.toString();
        }
        /** The body with every atom after the first sharing a variable with an earlier one where possible, builtins last. */
        private List<Atom> joinOrder(List<Atom> body) {
            List<Atom> pending = new java.util.ArrayList<>(body), out = new java.util.ArrayList<>();
            Set<String> bound = new java.util.HashSet<>();
            while (!pending.isEmpty()) {
                Atom best = null;
                int score = Integer.MIN_VALUE;
                for (Atom atom : pending) {
                    int shared = (int)atom.terms.stream().filter(bound::contains).count();
                    int current = shared + (atom.relation.startsWith("@") && !atom.relation.equals("@triple") ? -1000 : 0);
                    if (current > score) { best = atom; score = current; }
                }
                out.add(best);
                bound.addAll(best.terms);
                pending.remove(best);
            }
            return out;
        }
        private String triple(Atom a, List<String> literals) {
            if (a.relation.equals("@triple")) return "(" + String.join(" ", a.terms.stream().map(t -> term(t, literals)).toList()) + ")";
            if (a.relation.startsWith("@")) return a.relation.substring(1) + "(" + String.join(", ", a.terms.stream().map(t -> term(t, literals)).toList()) + ")";
            if (a.relation.equals(BOT)) {
                String bot = "<" + namespace + "_bot>";
                return "(" + bot + " " + bot + " " + bot + ")";
            }
            String s = term(a.terms.get(0), literals);
            String relation = resource(iri(namespace, a.relation), literals);
            return a.terms.size() == 1
                    ? "(" + s + " <" + RDF_TYPE + "> " + relation + ")"
                    : "(" + s + " " + relation + " " + term(a.terms.get(1), literals) + ")";
        }
        /** An IRI as rule text. Jena's rule tokenizer splits at its delimiters, so an IRI with one is bound by a builtin. */
        private String resource(String iri, List<String> literals) {
            if (iri.chars().noneMatch(c -> "()[],'\"<>".indexOf(c) >= 0 || Character.isWhitespace(c))) return "<" + iri + ">";
            String variable = "?literal" + literals.size();
            literals.add("probmatIri(\"" + java.util.Base64.getUrlEncoder().withoutPadding().encodeToString(
                    iri.getBytes(java.nio.charset.StandardCharsets.UTF_8)) + "\", " + variable + ")");
            return variable;
        }
        private String term(String t, List<String> literals) {
            if (!t.startsWith("#")) return "?" + t;
            if (!t.startsWith("#literal:")) return resource(constantNode(t).getURI(), literals);
            String variable = "?literal" + literals.size();
            // Jena's rule parser does not preserve arbitrary typed or language-tagged literals.
            literals.add("probmatLiteral(\"" + t.substring("#literal:".length()) + "\", " + variable + ")");
            return variable;
        }
    }

    static boolean variable(String t) { return t.startsWith("?"); }
    static Set<Atom> cq(Collection<Atom> atoms) {
        return java.util.Collections.unmodifiableSet(new LinkedHashSet<>(atoms.stream().sorted().toList()));
    }
    static Set<Atom> map(Set<Atom> atoms, Function<String, String> f) {
        return cq(atoms.stream().map(a -> a.map(f)).toList());
    }
    static Set<String> symbols(Collection<Atom> atoms) {
        Set<String> out = new LinkedHashSet<>();
        atoms.forEach(a -> out.add(a.relation));
        return out;
    }
    static List<Object> queriesJson(List<Set<Atom>> queries) {
        return queries.stream().map(c -> (Object)c.stream().sorted().map(Atom::json).toList()).toList();
    }
    static Map<String, Object> object(Object... fields) {
        Map<String, Object> out = new LinkedHashMap<>();
        for (int i = 0; i < fields.length; i += 2) out.put((String)fields[i], fields[i + 1]);
        return out;
    }
    static String json(Object value) { return JSON.toString(jsonValue(value)); }
    private static JsonValue jsonValue(Object value) {
        if (value instanceof Atom a) return jsonValue(a.json());
        if (value instanceof Map<?, ?> map) {
            JsonObject out = new JsonObject();
            map.forEach((k, v) -> out.put(k.toString(), jsonValue(v)));
            return out;
        }
        if (value instanceof Collection<?> items) {
            JsonArray out = new JsonArray();
            items.forEach(v -> out.add(jsonValue(v)));
            return out;
        }
        if (value instanceof String s) return new JsonString(s);
        return JSON.parseAny(value == null ? "null" : value.toString());
    }
}
