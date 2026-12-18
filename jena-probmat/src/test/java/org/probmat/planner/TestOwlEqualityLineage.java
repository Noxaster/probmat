package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestOwl2BenchCompatibility.*;
import static org.probmat.planner.TestTBoxCompiler.NS;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.IntPredicate;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.OWL;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.LineageDnf;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.prob.ExactDnf;
import org.probmat.rete.RecordingInfGraph;

/** Test-only rule encodings. */
public class TestOwlEqualityLineage {
    private static final String EQUALITY = """
            [sym: (?x owl:sameAs ?y) -> (?y owl:sameAs ?x)]
            [trans: (?x owl:sameAs ?y) (?y owl:sameAs ?z) -> (?x owl:sameAs ?z)]
            [replaceSubject: (?x owl:sameAs ?y) (?x rdf:type ex:Professor) -> (?y rdf:type ex:Professor)]
            """;
    private static final String FUNCTIONAL = """
            [functional: (?d ex:hasHead ?x) (?d ex:hasHead ?y) -> (?x owl:sameAs ?y)]
            """;
    private static final Triple BOTTOM = triple("_bot", "_bot", "_bot");

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void uncertainEqualityCarriesItsPremisesIntoClassSubstitution(Annotation mode) {
        double p = verify(mode, FUNCTIONAL + EQUALITY,
                facts(triple("department", "hasHead", "alice"), 0.4,
                        triple("department", "hasHead", "alicia"), 0.5, type("alice", "Professor"), 0.8),
                type("alicia", "Professor"), w -> all(w, 0, 1, 2));
        assertEquals(0.16, p, 1e-12);
        assertNotEquals(0.8, p, "Merging the names before tracking equality would lose two premises");
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void inverseFunctionalityMergesSubjectsWithSharedObjects(Annotation mode) {
        double p = verify(mode, """
                [inverse: (?x ex:isHeadOf ?d) (?y ex:isHeadOf ?d) -> (?x owl:sameAs ?y)]
                """ + EQUALITY,
                facts(triple("alice", "isHeadOf", "department"), 0.4,
                        triple("alicia", "isHeadOf", "department"), 0.5, type("alice", "Professor"), 0.8),
                type("alicia", "Professor"), w -> all(w, 0, 1, 2));
        assertEquals(0.16, p, 1e-12);
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void keysRequireBothClassMembershipsAndBothKeyAssertions(Annotation mode) {
        double p = verify(mode, """
                [key: (?x rdf:type ex:Student) (?y rdf:type ex:Student)
                      (?x ex:hasID ?id) (?y ex:hasID ?id) -> (?x owl:sameAs ?y)]
                """ + EQUALITY,
                facts(type("alice", "Student"), 0.9, type("alicia", "Student"), 0.8,
                        literal("alice", "hasID", "7"), 0.4, literal("alicia", "hasID", "7"), 0.5),
                same("alice", "alicia"), w -> all(w, 0, 1, 2, 3));
        assertEquals(0.144, p, 1e-12);
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void qualifiedCardinalityRequiresTheRestrictionClassAndBothFillers(Annotation mode) {
        double p = verify(mode, """
                [maxOne: (?s rdf:type ex:LeisureStudent) (?s ex:takesCourse ?a) (?s ex:takesCourse ?b)
                         (?a rdf:type ex:Course) (?b rdf:type ex:Course) -> (?a owl:sameAs ?b)]
                """ + EQUALITY,
                facts(type("alice", "LeisureStudent"), 0.7, triple("alice", "takesCourse", "courseA"), 0.4,
                        triple("alice", "takesCourse", "courseB"), 0.5, type("courseA", "Course"), 0.8,
                        type("courseB", "Course"), 0.9),
                same("courseA", "courseB"), w -> all(w, 0, 1, 2, 3, 4));
        assertEquals(0.1008, p, 1e-12);
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void differentNamesOnlyConflictWhenDifferenceIsStated(Annotation mode) {
        Map<Triple, Double> facts = facts(triple("department", "hasHead", "alice"), 0.4,
                triple("department", "hasHead", "alicia"), 0.5,
                Triple.create(uri("alice"), OWL.differentFrom.asNode(), uri("alicia")), 1.0);
        double p = verify(mode, FUNCTIONAL + EQUALITY + """
                [clash: (?x owl:sameAs ?y) (?x owl:differentFrom ?y) -> (ex:_bot ex:_bot ex:_bot)]
                """, facts, BOTTOM, w -> all(w, 0, 1, 2));
        assertEquals(0.2, p, 1e-12);
        facts.remove(Triple.create(uri("alice"), OWL.differentFrom.asNode(), uri("alicia")));
        assertEquals(0.0, verify(mode, FUNCTIONAL + EQUALITY + """
                [clash: (?x owl:sameAs ?y) (?x owl:differentFrom ?y) -> (ex:_bot ex:_bot ex:_bot)]
                """, facts, BOTTOM, w -> false), 1e-12);
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void alternativeEqualityProofsStillShareTheSameProfessorEvent(Annotation mode) {
        double p = verify(mode, FUNCTIONAL + EQUALITY,
                facts(triple("deptA", "hasHead", "alice"), 0.4, triple("deptA", "hasHead", "alicia"), 0.5,
                        triple("deptB", "hasHead", "alice"), 0.3, triple("deptB", "hasHead", "alicia"), 0.6,
                        type("alice", "Professor"), 0.8),
                type("alicia", "Professor"), w -> (all(w, 0, 1) || all(w, 2, 3)) && all(w, 4));
        assertEquals(0.2752, p, 1e-12);
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void equalityChainsRetainBothEdges(Annotation mode) {
        assertEquals(0.16, verify(mode, EQUALITY,
                facts(same("alice", "alicia"), 0.4, same("alicia", "ally"), 0.5, type("alice", "Professor"), 0.8),
                type("ally", "Professor"), w -> all(w, 0, 1, 2)), 1e-12);
    }

    @ParameterizedTest
    @EnumSource(Annotation.class)
    public void functionalDataPropertiesCompareValuesRatherThanSpelling(Annotation mode) {
        String rules = """
                [differentValues: (?s ex:hasAge ?a) (?s ex:hasAge ?b) notEqual(?a, ?b) -> (ex:_bot ex:_bot ex:_bot)]
                """;
        assertEquals(0.2, verify(mode, rules,
                facts(literal("alice", "hasAge", "21"), 0.4, literal("alice", "hasAge", "22"), 0.5),
                BOTTOM, w -> all(w, 0, 1)), 1e-12);
        assertEquals(0.0, verify(mode, rules,
                facts(literal("alice", "hasAge", "21"), 0.4, literal("alice", "hasAge", "021"), 0.5),
                BOTTOM, w -> false), 1e-12);
    }

    private static double verify(Annotation mode, String text, Map<Triple, Double> facts, Triple query, IntPredicate expected) {
        var graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((t, p) -> annotate(graph, t, p, mode));
        AnnotatedGraph abox = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
        assertEquals(facts.size(), abox.probabilities().size());
        String expanded = text.replaceAll("ex:([A-Za-z_][A-Za-z0-9_]*)", "<" + NS + "$1>")
                .replace("owl:sameAs", "<" + OWL.sameAs.getURI() + ">")
                .replace("owl:differentFrom", "<" + OWL.differentFrom.getURI() + ">")
                .replace("rdf:type", "<" + RDF.type.getURI() + ">");
        var recorder = new LineageRecorder(LineageScope.all());
        var inf = RecordingInfGraph.create(Rule.parseRules(expanded), abox.asserted(), recorder);
        try {
            inf.prepare();
            inf.seal();
            recorder.freeze();
            LineageDnf lineage = LineageDnf.build(recorder, abox::isAsserted, null, 4096);
            if (inf.contains(query)) assertTrue(lineage.isComplete(query));
            Set<Set<Triple>> clauses = lineage.clauses(query);
            List<Triple> variables = new ArrayList<>(facts.keySet());
            double oracle = 0;
            for (int world = 0; world < (1 << variables.size()); world++) {
                int w = world;
                boolean actual = clauses.stream().anyMatch(c -> c.stream().allMatch(t -> {
                    int index = variables.indexOf(t);
                    assertTrue(index >= 0, "A derived equality must not become an independent input event");
                    return all(w, index);
                }));
                assertEquals(expected.test(world), actual, "world " + world + ", " + mode);
                double weight = 1;
                for (int i = 0; i < variables.size(); i++) {
                    double p = facts.get(variables.get(i));
                    weight *= all(world, i) ? p : 1 - p;
                }
                if (expected.test(world)) oracle += weight;
            }
            double[] weights = lineage.variables().stream().mapToDouble(abox::probability).toArray();
            double actual = ExactDnf.probability(lineage.terms(query), weights);
            assertEquals(oracle, actual, 1e-12);
            return actual;
        } finally { inf.close(); graph.close(); }
    }

    private static boolean all(int world, int... indices) {
        for (int i : indices) if ((world & (1 << i)) == 0) return false;
        return true;
    }

    private static Map<Triple, Double> facts(Object... values) {
        Map<Triple, Double> facts = new LinkedHashMap<>();
        for (int i = 0; i < values.length; i += 2) facts.put((Triple)values[i], (Double)values[i + 1]);
        return facts;
    }

    private static Node uri(String local) { return NodeFactory.createURI(NS + local); }
    private static Triple type(String individual, String clazz) { return Triple.create(uri(individual), RDF.type.asNode(), uri(clazz)); }
    private static Triple same(String a, String b) { return Triple.create(uri(a), OWL.sameAs.asNode(), uri(b)); }
    private static Triple literal(String subject, String property, String value) {
        return Triple.create(uri(subject), uri(property), NodeFactory.createLiteralDT(value, XSDDatatype.XSDinteger));
    }
}
