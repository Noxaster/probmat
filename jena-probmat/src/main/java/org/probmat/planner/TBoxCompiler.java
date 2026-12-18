package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;

import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.rdf.model.Model;
import org.apache.jena.rdf.model.Property;
import org.apache.jena.rdf.model.RDFNode;
import org.apache.jena.rdf.model.Resource;
import org.apache.jena.rdf.model.Statement;
import org.apache.jena.riot.Lang;
import org.apache.jena.riot.RDFParser;
import org.apache.jena.vocabulary.RDF;
import org.apache.jena.vocabulary.RDFS;

/** Compiles the supported OWL RL axioms into provenance-preserving forward rules. */
public final class TBoxCompiler {
    private static final String OWL = "http://www.w3.org/2002/07/owl#";
    private static final Set<String> TOP_PROPERTIES = Set.of(OWL + "topObjectProperty", OWL + "topDataProperty");
    private static final Set<String> BOTTOM_PROPERTIES = Set.of(OWL + "bottomObjectProperty", OWL + "bottomDataProperty");
    private final Model model;
    private final String namespace;
    private final Map<String, RuleSpec> rules = new java.util.TreeMap<>();
    private final Map<String, Integer> arities = new LinkedHashMap<>();
    private final Set<org.apache.jena.graph.Triple> background = new java.util.LinkedHashSet<>();
    private boolean fullLineage;
    private int nextVariable;
    private final Set<RDFNode> assertedExpressions = new HashSet<>();
    /** Names used both as a class and as a property; their class gets the name with CLASS_PUN. */
    private final Set<String> punned;
    private final Set<String> arityConflicts = new java.util.TreeSet<>();
    private boolean bottomProperties;
    private boolean undefinedDatatype;

    private TBoxCompiler(Model model, String namespace, Set<String> punned) {
        this.model = model;
        this.namespace = namespace;
        this.punned = punned;
    }

    /** OWL 2 punning: a second pass gives the class of a punned name its own relation. */
    private static Ontology translate(Model model, String namespace, boolean equality) {
        TBoxCompiler first = new TBoxCompiler(model, namespace, Set.of());
        first.fullLineage = equality;
        Ontology ontology = first.translate();
        if (first.arityConflicts.isEmpty()) return ontology;
        TBoxCompiler second = new TBoxCompiler(model, namespace, Set.copyOf(first.arityConflicts));
        second.fullLineage = equality;
        ontology = second.translate();
        if (!second.arityConflicts.isEmpty()) throw unsupported("relation used with two arities", second.arityConflicts);
        return ontology;
    }

    public static Ontology read(Path tbox) {
        if (!Files.isRegularFile(tbox)) throw new IllegalArgumentException("TBox is required: " + tbox);
        try { return read(tbox, Files.readAllBytes(tbox)); }
        catch (IOException ex) { throw new UncheckedIOException(ex); }
    }

    static Ontology read(Path tbox, byte[] source) {
        return read(tbox, source, false);
    }

    static Ontology read(Path tbox, byte[] source, boolean equality) {
        Model model = org.apache.jena.rdf.model.ModelFactory.createDefaultModel();
        try {
            RDFParser.create().source(new ByteArrayInputStream(source)).base(tbox.toUri().toString()).lang(Lang.TURTLE).parse(model);
            String namespace = model.getNsPrefixURI("");
            if (namespace == null || namespace.isBlank()) namespace = defaultNamespace(model);
            return translate(model, namespace, equality);
        } finally {
            model.close();
        }
    }

    public static Ontology compile(Model model, String namespace) {
        if (namespace == null || !namespace.matches("[A-Za-z][A-Za-z0-9+.-]*:.*")) {
            throw new IllegalArgumentException("An absolute relation namespace is required");
        }
        return translate(model, namespace, false);
    }

    /** Without a default prefix: the namespace of the ontology IRI, or a fixed one; other IRIs stay full relation names. */
    private static String defaultNamespace(Model model) {
        List<Resource> ontologies = model.listResourcesWithProperty(RDF.type, model.createResource(OWL + "Ontology")).toList()
                .stream().filter(Resource::isURIResource).toList();
        if (ontologies.size() == 1) {
            String iri = ontologies.get(0).getURI();
            if (iri.matches("[A-Za-z][A-Za-z0-9+.-]*:.*")) return iri.endsWith("#") || iri.endsWith("/") ? iri : iri + "#";
        }
        return "urn:probmat:ontology:";
    }

    private Ontology translate() {
        validateVocabulary();
        for (Statement s : statements(RDFS.subClassOf)) subclass(s.getSubject(), s.getObject(), false, false);
        for (Statement s : statements(p("equivalentClass"))) {
            if (datatype(s.getSubject(), new HashSet<>())) continue;
            subclass(s.getSubject(), s.getObject(), false, false);
            subclass(s.getObject(), s.getSubject(), false, false);
        }
        for (String kind : List.of("intersectionOf", "unionOf", "complementOf")) {
            for (Statement s : statements(p(kind))) if (s.getSubject().isURIResource() && !datatype(s.getSubject(), new HashSet<>())) {
                subclass(s.getSubject(), s.getSubject(), false, true);
                subclass(s.getSubject(), s.getSubject(), true, false);
            }
        }
        for (Statement s : statements(RDFS.subPropertyOf)) {
            add(List.of(atom(s.getSubject(), "x", "y")), atom(s.getObject(), "x", "y"));
        }
        for (String kind : List.of("equivalentProperty", "inverseOf")) {
            for (Statement s : statements(p(kind))) {
                boolean inverse = kind.equals("inverseOf");
                add(List.of(atom(s.getSubject(), "x", "y")), atom(s.getObject(), inverse ? "y" : "x", inverse ? "x" : "y"));
                add(List.of(atom(s.getObject(), "x", "y")), atom(s.getSubject(), inverse ? "y" : "x", inverse ? "x" : "y"));
            }
        }
        for (Property kind : List.of(RDFS.domain, RDFS.range)) {
            for (Statement s : statements(kind)) {
                if (kind.equals(RDFS.range) && datatype(s.getObject(), new HashSet<>())) {
                    declare(s.getSubject(), 2);
                    for (String type : rangeTypes(s.getObject(), new HashSet<>())) {
                        add(List.of(atom(s.getSubject(), "x", "value"), new Atom("@probmatOutsideRange", "value", "#" + type)), new Atom(BOT));
                    }
                    continue;
                }
                nextVariable = 0;
                for (Conclusion c : rhs(s.getObject(), kind.equals(RDFS.domain) ? "x" : "y", 0, false)) {
                    add(join(List.of(atom(s.getSubject(), "x", "y")), c.extra), c.head);
                }
            }
        }
        for (Statement s : statements(RDF.type)) {
            if (!s.getObject().isURIResource()) continue;
            String type = s.getResource().getURI();
            Resource r = s.getSubject();
            if (type.equals(OWL + "Class") || type.equals(RDFS.Class.getURI())) {
                if (r.getURI() != null && r.getURI().equals(OWL + "Thing")) fullLineage = true;
                else if (!r.equals(model.createResource(OWL + "Nothing"))) declare(r, 1);
            }
            if (type.equals(OWL + "ObjectProperty") || type.equals(OWL + "DatatypeProperty")) declare(r, 2);
            if (type.equals(OWL + "DatatypeProperty")) {
                add(List.of(atom(r, "x", "value"), new Atom("@probmatOutsideRange", "value", "#" + RDFS.Literal.getURI())), new Atom(BOT));
            }
            if (type.equals(OWL + "FunctionalProperty")) {
                boolean data = model.contains(r, RDF.type, model.createResource(OWL + "DatatypeProperty"));
                // Two values of a data property contradict; two of an object property are equal individuals.
                if (!data) fullLineage = true;
                add(List.of(atom(r, "x", "a"), atom(r, "x", "b"), new Atom(data ? "@probmatDifferentValues" : "@notEqual", "a", "b")),
                        data ? new Atom(BOT) : new Atom(SAME, "a", "b"));
            }
            if (type.equals(OWL + "InverseFunctionalProperty")) {
                fullLineage = true;
                add(List.of(atom(r, "a", "x"), atom(r, "b", "x"), new Atom("@notEqual", "a", "b")), new Atom(SAME, "a", "b"));
            }
            if (type.equals(OWL + "SymmetricProperty")) add(List.of(atom(r, "x", "y")), atom(r, "y", "x"));
            if (type.equals(OWL + "TransitiveProperty")) add(List.of(atom(r, "x", "y"), atom(r, "y", "z")), atom(r, "x", "z"));
            if (type.equals(OWL + "AsymmetricProperty")) add(List.of(atom(r, "x", "y"), atom(r, "y", "x")), new Atom(BOT));
            if (type.equals(OWL + "IrreflexiveProperty")) add(List.of(atom(r, "x", "x")), new Atom(BOT));
            if (type.equals(OWL + "ReflexiveProperty")) {
                // Outside OWL 2 RL, as a rule over the individuals that occur: owl:Thing holds for each of them.
                fullLineage = true;
                add(List.of(new Atom(OWL + "Thing", "x")), atom(r, "x", "x"));
            }
        }
        for (Statement s : statements(p("propertyChainAxiom"))) {
            List<RDFNode> chain = list(s.getObject());
            if (chain.size() < 2) throw unsupported("property chain needs at least two properties", s);
            List<Atom> body = new ArrayList<>();
            for (int i = 0; i < chain.size(); i++) body.add(atom(chain.get(i), "v" + i, "v" + (i + 1)));
            add(body, atom(s.getSubject(), "v0", "v" + chain.size()));
        }
        for (Statement s : statements(p("disjointWith"))) disjoint(s.getSubject(), s.getObject());
        for (Statement s : statements(p("propertyDisjointWith"))) {
            add(List.of(atom(s.getSubject(), "x", "y"), atom(s.getObject(), "x", "y")), new Atom(BOT));
        }
        for (boolean classes : List.of(true, false)) {
            Resource type = model.createResource(OWL + (classes ? "AllDisjointClasses" : "AllDisjointProperties"));
            for (Resource r : model.listResourcesWithProperty(RDF.type, type).toList()) {
                List<RDFNode> members = list(required(r, "members"));
                if (members.size() < 2) throw unsupported("disjoint list needs at least two members", r);
                for (int i = 0; i < members.size(); i++) for (int j = i + 1; j < members.size(); j++) {
                    if (classes) disjoint(members.get(i), members.get(j));
                    else add(List.of(atom(members.get(i), "x", "y"), atom(members.get(j), "x", "y")), new Atom(BOT));
                }
            }
        }
        for (Statement s : statements(p("hasKey"))) {
            fullLineage = true;
            List<RDFNode> keys = list(s.getObject());
            if (keys.isEmpty()) throw unsupported("empty key", s);
            Resource keyClass = s.getSubject().isURIResource() ? s.getSubject() : expressionClass(s.getSubject());
            List<Atom> body = new ArrayList<>(List.of(atom(keyClass, "a"), atom(keyClass, "b")));
            for (int i = 0; i < keys.size(); i++) {
                RDFNode key = keys.get(i);
                String relation = key.isURIResource() ? symbol(key, 2) : null;
                if (model.contains(key.asResource(), RDF.type, model.createResource(OWL + "DatatypeProperty"))) {
                    relation = org.probmat.rete.OwlRlBuiltins.KEY_NAMESPACE
                            + java.util.HexFormat.of().formatHex(key.asResource().getURI().getBytes(java.nio.charset.StandardCharsets.UTF_8));
                    add(List.of(atom(key, "x", "value"), new Atom("@probmatValueKey", "value", "key")), new Atom(relation, "x", "key"));
                }
                body.add(relation == null ? atom(key, "a", "k" + i) : new Atom(relation, "a", "k" + i));
                body.add(relation == null ? atom(key, "b", "k" + i) : new Atom(relation, "b", "k" + i));
            }
            body.add(new Atom("@notEqual", "a", "b"));
            add(body, new Atom(SAME, "a", "b"));
        }
        for (Resource r : model.listResourcesWithProperty(RDF.type, model.createResource(OWL + "AllDifferent")).toList()) {
            fullLineage = true;
            RDFNode members = value(r, "distinctMembers");
            if (members == null) members = required(r, "members");
            List<RDFNode> names = list(members);
            for (int i = 0; i < names.size(); i++) for (int j = i + 1; j < names.size(); j++) {
                if (!names.get(i).isURIResource() || !names.get(j).isURIResource()) throw unsupported("non-named AllDifferent member", r);
                background.add(org.apache.jena.graph.Triple.create(names.get(i).asNode(), p("differentFrom").asNode(), names.get(j).asNode()));
            }
        }
        for (Resource r : model.listResourcesWithProperty(RDF.type, model.createResource(OWL + "NegativePropertyAssertion")).toList()) {
            RDFNode subject = required(r, "sourceIndividual"), property = required(r, "assertionProperty");
            RDFNode object = value(r, "targetIndividual");
            if (object == null) object = required(r, "targetValue");
            if (!subject.isURIResource() || !(object.isURIResource() || object.isLiteral())) throw unsupported("anonymous negative assertion", r);
            fullLineage = true;
            add(List.of(atom(property, constant(subject.asNode()), constant(object.asNode()))), new Atom(BOT));
        }
        for (Statement s : model.listStatements().toList()) {
            if (s.getPredicate().equals(RDF.type) && s.getObject().isAnon()) {
                if (value(s.getObject(), "oneOf") != null || value(s.getObject(), "unionOf") != null
                        || value(s.getObject(), "someValuesFrom") != null) {
                    throw unsupported("non-RL class assertion", s.getObject());
                }
                Resource expression = expressionClass(s.getObject());
                background.add(org.apache.jena.graph.Triple.create(s.getSubject().asNode(), RDF.type.asNode(), expression.asNode()));
                fullLineage = true;
                continue;
            }
            String pred = s.getPredicate().getURI();
            boolean individualType = s.getPredicate().equals(RDF.type) && s.getObject().isURIResource()
                    && (arities.getOrDefault(symbolOrNull(s.getObject(), 1), 0) == 1 || s.getResource().getURI().equals(OWL + "NamedIndividual"));
            if (individualType || arities.getOrDefault(symbolOrNull(s.getPredicate(), 2), 0) == 2
                    || pred.equals(SAME) || pred.equals(DIFFERENT)) {
                background.add(s.asTriple());
                fullLineage = true;
            }
        }
        if (bottomProperties) for (String bottom : BOTTOM_PROPERTIES) if (arities.containsKey(bottom)) {
            add(List.of(new Atom(bottom, "x", "y")), new Atom(BOT));
        }
        if (fullLineage) {
            equalityRules();
            for (Statement s : model.listStatements().toList()) {
                for (RDFNode n : List.of(s.getSubject(), s.getPredicate(), s.getObject())) if (n.isURIResource()) {
                    background.add(org.apache.jena.graph.Triple.create(n.asNode(), p("sameAs").asNode(), n.asNode()));
                    background.add(org.apache.jena.graph.Triple.create(n.asNode(), RDF.type.asNode(), model.createResource(OWL + "Thing").asNode()));
                }
            }
        }
        return new Ontology(namespace, new ArrayList<>(rules.values()), arities, new ArrayList<>(background), fullLineage);
    }

    private String symbolOrNull(RDFNode node, int arity) {
        if (!node.isURIResource()) return "";
        return punnedName(relationName(namespace, node.asResource().getURI()), arity);
    }

    private String punnedName(String name, int arity) {
        return arity == 1 && punned.contains(name) ? name + CLASS_PUN : name;
    }

    private void equalityRules() {
        register(new Atom(SAME, "x", "y"));
        register(new Atom(DIFFERENT, "x", "y"));
        register(new Atom(OWL + "Thing", "x"));
        register(new Atom(OWL + "NamedIndividual", "x"));
        add(List.of(new Atom(SAME, "x", "y")), new Atom(SAME, "y", "x"));
        add(List.of(new Atom(SAME, "x", "y"), new Atom(SAME, "y", "z"), new Atom("@notEqual", "x", "z")), new Atom(SAME, "x", "z"));
        add(List.of(new Atom(DIFFERENT, "x", "y")), new Atom(DIFFERENT, "y", "x"));
        add(List.of(new Atom(SAME, "x", "y"), new Atom(DIFFERENT, "x", "y")), new Atom(BOT));
        // Generic replacement also covers predicates present only in the ABox.
        add(List.of(new Atom(SAME, "x", "y"), new Atom("@triple", "x", "p", "o"), new Atom("@notEqual", "x", "y")), new Atom("@triple", "y", "p", "o"));
        add(List.of(new Atom(SAME, "x", "y"), new Atom("@triple", "s", "p", "x"), new Atom("@notEqual", "x", "y")), new Atom("@triple", "s", "p", "y"));
        add(List.of(new Atom(SAME, "x", "y"), new Atom("@triple", "s", "x", "o"), new Atom("@notEqual", "x", "y")), new Atom("@triple", "s", "y", "o"));
        add(List.of(new Atom(OWL + "Nothing", "x")), new Atom(BOT));
    }

    private void declare(Resource r, int arity) {
        if (r.isURIResource()) register(new Atom(symbol(r, arity), arity == 1 ? List.of("x") : List.of("x", "y")));
    }

    private void subclass(RDFNode left, RDFNode right, boolean expandLeft, boolean expandRight) {
        nextVariable = 0;
        List<List<Atom>> bodies = lhs(left, "x", 0, expandLeft);
        List<Conclusion> heads = rhs(right, "x", 0, expandRight);
        for (List<Atom> body : bodies) for (Conclusion head : heads) add(join(body, head.extra), head.head);
    }

    private void disjoint(RDFNode a, RDFNode b) {
        nextVariable = 0;
        for (List<Atom> left : lhs(a, "x", 0, false)) {
            for (List<Atom> right : lhs(b, "x", 0, false)) add(join(left, right), new Atom(BOT));
        }
    }

    private List<List<Atom>> lhs(RDFNode node, String x, int depth, boolean expand) {
        checkDepth(node, depth);
        if (datatype(node, new HashSet<>())) {
            undefinedDatatype = false;
            List<String> types = rangeTypes(node, new HashSet<>());
            // Membership in a datatype without a definition cannot be established, so the body never holds.
            if (undefinedDatatype) return List.of();
            return List.of(types.stream().map(t -> new Atom("@probmatInRange", x, "#" + t)).toList());
        }
        if (node.isURIResource() && !expand) {
            if (node.asResource().getURI().equals(OWL + "Nothing")) return List.of();
            if (node.asResource().getURI().equals(OWL + "Thing")) return List.of(List.of());
            return List.of(List.of(atom(node, x)));
        }
        RDFNode value = value(node, "intersectionOf");
        if (value != null) {
            List<List<Atom>> out = List.of(List.of());
            for (RDFNode part : list(value)) {
                List<List<Atom>> next = new ArrayList<>();
                for (List<Atom> a : out) for (List<Atom> b : lhs(part, x, depth + 1, false)) next.add(join(a, b));
                out = next;
            }
            return out;
        }
        value = value(node, "unionOf");
        if (value != null) {
            List<List<Atom>> out = new ArrayList<>();
            for (RDFNode part : list(value)) out.addAll(lhs(part, x, depth + 1, false));
            return out;
        }
        value = value(node, "oneOf");
        if (value != null) {
            fullLineage = true;
            return list(value).stream().map(n -> {
                if (!n.isURIResource()) throw unsupported("non-named individual in object enumeration", n);
                return List.of(new Atom(SAME, x, constant(n.asNode())));
            }).toList();
        }
        RDFNode property = value(node, "onProperty");
        if (property != null) {
            value = value(node, "someValuesFrom");
            if (value != null) {
                String y = fresh();
                List<List<Atom>> out = new ArrayList<>();
                for (List<Atom> b : lhs(value, y, depth + 1, false)) out.add(join(List.of(atom(property, x, y)), b));
                return out;
            }
            value = value(node, "hasValue");
            if (value != null && (value.isURIResource() || value.isLiteral())) {
                if (value.isLiteral()) fullLineage = true;
                return List.of(List.of(atom(property, x, constant(value.asNode()))));
            }
            if (self(node)) return List.of(List.of(atom(property, x, x)));
        }
        throw unsupported("class expression in a rule body", node);
    }

    private record Conclusion(List<Atom> extra, Atom head) {}

    private List<Conclusion> rhs(RDFNode node, String x, int depth, boolean expand) {
        checkDepth(node, depth);
        if (datatype(node, new HashSet<>())) {
            return rangeTypes(node, new HashSet<>()).stream().map(t -> new Conclusion(
                    List.of(new Atom("@probmatOutsideRange", x, "#" + t)), new Atom(BOT))).toList();
        }
        if (node.isURIResource() && !expand) {
            if (node.asResource().getURI().equals(OWL + "Nothing")) return List.of(new Conclusion(List.of(), new Atom(BOT)));
            if (node.asResource().getURI().equals(OWL + "Thing")) return List.of();
            return List.of(new Conclusion(List.of(), atom(node, x)));
        }
        RDFNode value = value(node, "intersectionOf");
        if (value != null) {
            List<Conclusion> out = new ArrayList<>();
            for (RDFNode part : list(value)) out.addAll(rhs(part, x, depth + 1, false));
            return out;
        }
        value = value(node, "complementOf");
        if (value != null) return lhs(value, x, depth + 1, false).stream().map(b -> new Conclusion(b, new Atom(BOT))).toList();
        RDFNode property = value(node, "onProperty");
        if (property != null) {
            value = value(node, "allValuesFrom");
            if (value != null) {
                String y = fresh();
                List<Conclusion> out = new ArrayList<>();
                for (Conclusion c : rhs(value, y, depth + 1, false)) out.add(new Conclusion(join(List.of(atom(property, x, y)), c.extra), c.head));
                return out;
            }
            value = value(node, "hasValue");
            if (value != null && (value.isURIResource() || value.isLiteral())) {
                if (value.isLiteral()) fullLineage = true;
                return List.of(new Conclusion(List.of(), atom(property, x, constant(value.asNode()))));
            }
            if (self(node)) return List.of(new Conclusion(List.of(), atom(property, x, x)));
            RDFNode max = value(node, "maxCardinality"), qualified = value(node, "maxQualifiedCardinality");
            if (one(max) || one(qualified)) {
                String a = fresh(), b = fresh();
                RDFNode filler = qualified == null ? null : value(node, "onClass");
                if (qualified != null && filler == null) filler = required(node, "onDataRange");
                boolean data = model.contains(property.asResource(), RDF.type, p("DatatypeProperty"))
                        || filler != null && datatype(filler, new HashSet<>());
                if (!data) fullLineage = true;
                List<List<Atom>> left = filler == null ? List.of(List.of()) : lhs(filler, a, depth + 1, false);
                List<List<Atom>> right = filler == null ? List.of(List.of()) : lhs(filler, b, depth + 1, false);
                List<Conclusion> out = new ArrayList<>();
                for (List<Atom> l : left) for (List<Atom> r : right) {
                    List<Atom> extra = join(List.of(atom(property, x, a), atom(property, x, b), new Atom(data ? "@probmatDifferentValues" : "@notEqual", a, b)), join(l, r));
                    out.add(new Conclusion(extra, data ? new Atom(BOT) : new Atom(SAME, a, b)));
                }
                return out;
            }
            if (zero(max) || zero(qualified)) {
                String y = fresh();
                RDFNode filler = value(node, "onClass");
                if (qualified != null && filler == null) filler = required(node, "onDataRange");
                List<List<Atom>> bodies = qualified == null || filler == null ? List.of(List.of()) : lhs(filler, y, depth + 1, false);
                return bodies.stream().map(b -> new Conclusion(join(List.of(atom(property, x, y)), b), new Atom(BOT))).toList();
            }
        }
        throw unsupported("class expression in a rule head", node);
    }

    /** owl:hasSelf true (outside OWL 2 RL): the individual is related to itself, r(x, x). */
    private boolean self(RDFNode node) {
        RDFNode value = value(node, "hasSelf");
        if (value == null) return false;
        if (!value.isLiteral() || !value.asLiteral().getLexicalForm().equals("true")) throw unsupported("owl:hasSelf other than true", node);
        return true;
    }

    private static boolean zero(RDFNode n) {
        return n != null && n.isLiteral() && n.asLiteral().getLexicalForm().matches("[+]?[0]+");
    }
    private static boolean one(RDFNode n) {
        return n != null && n.isLiteral() && n.asLiteral().getLexicalForm().matches("[+]?[0]*1");
    }

    private void add(List<Atom> body, Atom head) {
        // Every pair is in a top property: a rule that concludes one adds nothing; one that reads it joins all pairs.
        if (TOP_PROPERTIES.contains(head.relation())) {
            body.forEach(this::register);
            return;
        }
        for (Atom a : body) if (TOP_PROPERTIES.contains(a.relation())) throw unsupported("predefined top property in a rule body", a.relation());
        if (body.isEmpty()) throw unsupported("universal rule with no finite body", head);
        if (body.contains(head)) return;
        Set<String> bound = new HashSet<>();
        body.forEach(a -> bound.addAll(a.terms()));
        for (String t : head.terms()) if (!t.startsWith("#") && !bound.contains(t)) throw unsupported("unbound head variable", head);
        Map<String, String> renaming = new LinkedHashMap<>();
        java.util.function.Function<String, String> rename = t -> t.startsWith("#") ? t : renaming.computeIfAbsent(t, k -> "v" + renaming.size());
        Atom h = head.map(rename);
        List<Atom> b = body.stream().map(a -> a.map(rename)).distinct()
                .sorted(java.util.Comparator.comparing((Atom a) -> a.relation().startsWith("@") && !a.relation().equals("@triple")).thenComparing(a -> a)).toList();
        b.forEach(this::register);
        register(h);
        RuleSpec rule = new RuleSpec(b, h);
        rules.putIfAbsent(json(rule.json()), rule);
    }

    private void register(Atom atom) {
        if (atom.relation().equals(BOT) || atom.relation().startsWith("@")) return;
        Integer old = arities.putIfAbsent(atom.relation(), atom.terms().size());
        if (old != null && old != atom.terms().size()) arityConflicts.add(atom.relation());
    }

    private Atom atom(RDFNode node, String... terms) {
        if (node.isAnon() && terms.length == 2) {
            RDFNode inverse = value(node, "inverseOf");
            if (inverse != null) return atom(inverse, terms[1], terms[0]);
        }
        return new Atom(symbol(node, terms.length), terms);
    }
    private String symbol(RDFNode node, int arity) {
        if (!node.isURIResource()) throw unsupported("anonymous relation", node);
        String uri = node.asResource().getURI();
        if (BOTTOM_PROPERTIES.contains(uri)) bottomProperties = true;
        if (!uri.startsWith(namespace)) return punnedName(uri, arity);
        String local = uri.substring(namespace.length());
        if (local.isEmpty() || local.equals(BOT) || local.equals("_bot")) throw unsupported("reserved relation name", uri);
        return punnedName(relationName(namespace, uri), arity);
    }
    private String fresh() { return "u" + nextVariable++; }
    private Property p(String local) { return model.createProperty(OWL + local); }
    private List<Statement> statements(Property p) { return model.listStatements(null, p, (RDFNode)null).toList(); }
    private RDFNode value(RDFNode node, String property) {
        if (!node.isResource()) throw unsupported("literal class expression", node);
        List<RDFNode> values = model.listObjectsOfProperty(node.asResource(), p(property)).toList();
        if (values.size() > 1) throw unsupported("multiple values of owl:" + property, node);
        return values.isEmpty() ? null : values.get(0);
    }
    private RDFNode required(RDFNode node, String property) {
        RDFNode value = value(node, property);
        if (value == null) throw unsupported("missing owl:" + property, node);
        return value;
    }
    private List<RDFNode> list(RDFNode head) {
        List<RDFNode> out = new ArrayList<>();
        Set<RDFNode> seen = new HashSet<>();
        while (!head.equals(RDF.nil)) {
            if (!head.isResource() || !seen.add(head)) throw unsupported("malformed or cyclic RDF list", head);
            List<RDFNode> first = model.listObjectsOfProperty(head.asResource(), RDF.first).toList();
            List<RDFNode> rest = model.listObjectsOfProperty(head.asResource(), RDF.rest).toList();
            if (first.size() != 1 || rest.size() != 1) throw unsupported("malformed RDF list", head);
            out.add(first.get(0));
            head = rest.get(0);
        }
        return out;
    }
    private void validateVocabulary() {
        Set<String> unsupportedProperties = Set.of("imports", "disjointUnionOf", "onDatatype", "datatypeComplementOf", "withRestrictions");
        Set<String> unsupportedTypes = Set.<String>of();
        for (Statement s : model.listStatements().toList()) {
            String uri = s.getPredicate().getURI();
            if (uri.startsWith(OWL) && unsupportedProperties.contains(uri.substring(OWL.length()))) throw unsupported("owl:" + uri.substring(OWL.length()), s);
            if (s.getPredicate().equals(RDF.type) && s.getObject().isURIResource()) {
                String type = s.getResource().getURI();
                if (type.startsWith(OWL) && unsupportedTypes.contains(type.substring(OWL.length()))) throw unsupported("owl:" + type.substring(OWL.length()), s);
            }
            if (uri.equals(OWL + "hasValue") && !(s.getObject().isURIResource() || s.getObject().isLiteral())) throw unsupported("anonymous hasValue", s);
            if (s.getSubject().isURIResource() && model.contains(s.getSubject(), RDF.type, p("Restriction"))) {
                throw unsupported("named RDF restriction; use an anonymous class expression", s);
            }
        }
    }
    private boolean datatype(RDFNode node, Set<RDFNode> seen) {
        if (!seen.add(node)) return false;
        if (node.isLiteral()) return true;
        if (node.equals(RDFS.Literal)) return true;
        if (node.isURIResource() && node.asResource().getURI().startsWith("http://www.w3.org/2001/XMLSchema#")) return true;
        if (model.contains(node.asResource(), RDF.type, RDFS.Datatype)) return true;
        for (String kind : List.of("intersectionOf", "unionOf")) {
            RDFNode head = value(node, kind);
            if (head != null) for (RDFNode child : list(head)) if (datatype(child, seen)) return true;
        }
        return false;
    }

    private List<String> rangeTypes(RDFNode node, Set<RDFNode> seen) {
        if (!seen.add(node)) throw unsupported("cyclic datatype definition", node);
        if (node.equals(RDFS.Literal)) return List.of(RDFS.Literal.getURI());
        RDFNode definition = value(node, "equivalentClass");
        if (definition != null) return rangeTypes(definition, seen);
        RDFNode intersection = value(node, "intersectionOf");
        if (intersection != null) return list(intersection).stream().flatMap(n -> rangeTypes(n, new HashSet<>(seen)).stream()).distinct().toList();
        if (node.isURIResource()) {
            // Jena registers a placeholder for a datatype once it has read a literal of it; that is not a definition.
            var type = org.apache.jena.datatypes.TypeMapper.getInstance().getTypeByName(node.asResource().getURI());
            if (type != null && !org.probmat.rete.OwlRlBuiltins.unknownDatatype(type)) return List.of(node.asResource().getURI());
        }
        if (node.isURIResource()) {
            // A named datatype with no definition has an unknown value space: no literal provably lies outside it.
            undefinedDatatype = true;
            return List.of();
        }
        throw unsupported("datatype range", node);
    }

    private Resource expressionClass(RDFNode node) {
        String key = expressionKey(node, new HashSet<>());
        Resource helper = model.createResource("urn:probmat:internal:class:" + org.probmat.io.PlanBundle.sha256(key.getBytes(java.nio.charset.StandardCharsets.UTF_8)));
        if (!assertedExpressions.add(node)) return helper;
        fullLineage = true;
        if (value(node, "allValuesFrom") != null || value(node, "maxCardinality") != null
                || value(node, "maxQualifiedCardinality") != null || value(node, "complementOf") != null) {
            subclass(helper, node, false, false);
        } else {
            subclass(node, helper, false, false);
            if (value(node, "oneOf") == null && value(node, "unionOf") == null && value(node, "someValuesFrom") == null) subclass(helper, node, false, false);
        }
        return helper;
    }

    private String expressionKey(RDFNode node, Set<RDFNode> path) {
        if (!node.isAnon()) return org.apache.jena.riot.out.NodeFmtLib.strNT(node.asNode());
        if (!path.add(node)) throw unsupported("cyclic class expression", node);
        return model.listStatements(node.asResource(), null, (RDFNode)null).toList().stream()
                .map(s -> s.getPredicate().getURI() + "=" + expressionKey(s.getObject(), new HashSet<>(path)))
                .sorted().collect(java.util.stream.Collectors.joining(";", "[", "]"));
    }
    private static void checkDepth(RDFNode node, int depth) {
        if (depth > 64) throw unsupported("cyclic or excessively nested class expression", node);
    }
    private static List<Atom> join(List<Atom> a, List<Atom> b) {
        List<Atom> result = new ArrayList<>(a);
        result.addAll(b);
        return result;
    }
    private static IllegalArgumentException unsupported(String what, Object node) {
        return new IllegalArgumentException("Unsupported TBox construct (" + what + "): " + node);
    }
}
