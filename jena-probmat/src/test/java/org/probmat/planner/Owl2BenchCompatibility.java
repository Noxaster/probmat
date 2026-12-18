package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;

import java.io.StringWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.security.MessageDigest;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;

import org.apache.jena.rdf.model.Model;
import org.apache.jena.rdf.model.ModelFactory;
import org.apache.jena.rdf.model.RDFNode;
import org.apache.jena.rdf.model.Resource;
import org.apache.jena.rdf.model.Statement;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.vocabulary.OWL;
import org.apache.jena.vocabulary.RDF;
import org.apache.jena.vocabulary.RDFS;

/** Audits isolated schema axioms without weakening the ontology passed to the compiler. */
public final class Owl2BenchCompatibility {
    private static final Set<String> AXIOMS = Set.of(
            RDFS.subClassOf.getURI(), RDFS.subPropertyOf.getURI(), RDFS.domain.getURI(), RDFS.range.getURI(),
            OWL.NS + "equivalentClass", OWL.NS + "equivalentProperty", OWL.NS + "inverseOf",
            OWL.NS + "propertyChainAxiom", OWL.NS + "disjointWith", OWL.NS + "propertyDisjointWith",
            OWL.NS + "hasKey", OWL.NS + "imports", OWL.NS + "sameAs", OWL.NS + "differentFrom");
    private static final Set<String> TYPES = Set.of(
            "Class", "ObjectProperty", "DatatypeProperty", "FunctionalProperty", "InverseFunctionalProperty",
            "TransitiveProperty", "SymmetricProperty", "AsymmetricProperty", "IrreflexiveProperty",
            "ReflexiveProperty", "AllDifferent", "AllDisjointClasses", "AllDisjointProperties", "NegativePropertyAssertion");

    private Owl2BenchCompatibility() {}

    public static void main(String[] args) throws Exception {
        if (args.length != 3) throw new IllegalArgumentException(
                "Usage: Owl2BenchCompatibility <ontology-file> <namespace> <new-report.json>");
        Path source = Path.of(args[0]);
        Model model = RDFDataMgr.loadModel(source.toUri().toString());
        try {
            Map<String, Object> report = inspect(model, args[1]);
            report.put("input_sha256", HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(Files.readAllBytes(source))));
            Files.writeString(Path.of(args[2]), json(report), StandardOpenOption.CREATE_NEW);
        } finally { model.close(); }
    }

    static Map<String, Object> inspect(Model model, String namespace) {
        Map<String, Integer> predicates = new TreeMap<>(), types = new TreeMap<>();
        List<Statement> statements = model.listStatements().toList();
        statements.sort(java.util.Comparator.comparing(Statement::toString));
        for (Statement s : statements) {
            predicates.merge(s.getPredicate().getURI(), 1, Integer::sum);
            if (s.getPredicate().equals(RDF.type) && s.getObject().isURIResource()) {
                types.merge(s.getResource().getURI(), 1, Integer::sum);
            }
        }
        Map<String, Object> full = compile(model, namespace);
        List<Object> axioms = new ArrayList<>();
        Map<String, Map<String, Integer>> summary = new TreeMap<>();
        Set<Statement> accounted = new HashSet<>();
        for (Statement root : statements) {
            if (!isRoot(root)) continue;
            Model focus = fragment(model, root);
            try {
                accounted.addAll(focus.listStatements().toList());
                String feature = root.getPredicate().equals(RDF.type)
                        ? root.getResource().getURI() : root.getPredicate().getURI();
                Map<String, Object> result = compile(focus, namespace);
                String status = (String)result.get("status");
                summary.computeIfAbsent(feature, k -> new TreeMap<>()).merge(status, 1, Integer::sum);
                StringWriter turtle = new StringWriter();
                focus.setNsPrefix("", namespace);
                focus.setNsPrefix("owl", OWL.NS);
                focus.setNsPrefix("rdfs", RDFS.uri);
                focus.setNsPrefix("rdf", RDF.uri);
                focus.write(turtle, "TTL");
                axioms.add(object("feature", feature, "subject", root.getSubject().toString(),
                        "result", result, "fragment_turtle", turtle.toString()));
            } finally { focus.close(); }
        }
        List<String> background = new ArrayList<>(), metadata = new ArrayList<>(), unclassified = new ArrayList<>();
        for (Statement s : statements) {
            if (accounted.contains(s)) continue;
            if (background(model, s)) background.add(s.toString());
            else if (metadata(s)) metadata.add(s.toString());
            else unclassified.add(s.toString());
        }
        return object("scope", "Isolated compiler acceptance and triple inventory; not full OWL conformance or a dataset filter",
                "namespace", namespace, "triples", model.size(), "predicates", predicates, "types", types,
                "full_compiler", full, "axiom_summary", summary, "axioms", axioms,
                "accounted_axiom_triples", accounted.size(), "background_assertions", background,
                "metadata", metadata, "unclassified_statements", unclassified);
    }

    private static Map<String, Object> compile(Model model, String namespace) {
        try {
            Ontology ontology = TBoxCompiler.compile(model, namespace);
            ontology.jenaRules();
            return object("status", "accepted", "rules", ontology.rules().size(), "relations", ontology.arities().size());
        } catch (IllegalArgumentException ex) {
            return object("status", "rejected", "reason", ex.getMessage());
        }
    }

    private static boolean isRoot(Statement s) {
        if (AXIOMS.contains(s.getPredicate().getURI())) return true;
        if (!s.getPredicate().equals(RDF.type) || !s.getObject().isURIResource()) return false;
        String type = s.getResource().getURI();
        if (!type.startsWith(OWL.NS) || !TYPES.contains(type.substring(OWL.NS.length()))) return false;
        return !type.equals(OWL.Class.getURI()) || s.getSubject().isURIResource();
    }

    private static Model fragment(Model source, Statement root) {
        Model fragment = ModelFactory.createDefaultModel();
        fragment.add(root);
        ArrayDeque<Resource> pending = new ArrayDeque<>();
        if (root.getSubject().isAnon()) pending.add(root.getSubject());
        if (root.getObject().isAnon()) pending.add(root.getResource());
        Set<Resource> seen = new HashSet<>();
        while (!pending.isEmpty()) {
            Resource node = pending.remove();
            if (!seen.add(node)) continue;
            for (Statement s : source.listStatements(node, null, (RDFNode)null).toList()) {
                fragment.add(s);
                if (s.getObject().isAnon()) pending.add(s.getResource());
            }
        }
        return fragment;
    }

    private static boolean background(Model model, Statement s) {
        if (s.getPredicate().equals(RDF.type) && s.getObject().isURIResource()) {
            Resource type = s.getResource();
            return type.getURI().equals(OWL.NS + "NamedIndividual") || model.contains(type, RDF.type, OWL.Class);
        }
        return model.contains(s.getPredicate(), RDF.type, OWL.ObjectProperty)
                || model.contains(s.getPredicate(), RDF.type, OWL.DatatypeProperty);
    }

    private static boolean metadata(Statement s) {
        return s.getPredicate().equals(RDFS.comment) || s.getPredicate().equals(RDFS.label)
                || (s.getPredicate().equals(RDF.type) && s.getObject().equals(OWL.Ontology));
    }
}
