package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestOwl2BenchCompatibility.*;
import static org.probmat.planner.TestTBoxCompiler.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.apache.jena.vocabulary.OWL;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestOwlRlExtensions {
    @TempDir Path temporary;
    private record Run(PlanSet plans, ProbMatEngine engine) {}

    private Run run(String schema, Map<Triple, Double> facts, Annotation mode) throws Exception {
        Path directory = Files.createTempDirectory(temporary, "input-");
        Path tbox = directory.resolve("tbox.ttl");
        Files.writeString(tbox, PREFIXES + "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> . " + schema);
        PlanGenerator.generate(tbox, directory.resolve("plans"));
        var plans = PlanSet.read(directory.resolve("plans"));
        var graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((triple, p) -> annotate(graph, triple, p, mode));
        return new Run(plans, new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(directory.resolve("plans/rules.jena")))));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void aboxEqualitySelectsMatchingPlansAndPreservesConditioning(Annotation mode) throws Exception {
        Triple equality = Triple.create(uri("alice"), OWL.sameAs.asNode(), uri("alicia"));
        var run = run(":Professor a owl:Class .", facts(equality, .2, type("alice", "Professor"), .8), mode);
        Triple answer = type("alicia", "Professor");
        assertTrue(run.engine.graph().contains(answer));
        assertEquals(.16, run.engine.probability(answer), 1e-12);
        assertEquals(.16, run.engine.conditionalProbability(answer).orElseThrow(), 1e-12);
        assertFalse(run.engine.guardHolds(answer));
        assertEquals(PlanSet.Kind.SAFE, run.plans.relations().get("Professor").kind());
        var inconsistent = run(":Professor owl:disjointWith :Student .",
                facts(equality, .2, type("alice", "Professor"), .8, type("alicia", "Student"), 1.), mode).engine;
        assertEquals(.84, inconsistent.consistency(), 1e-12);
        assertEquals(0, inconsistent.conditionalProbability(answer).orElseThrow(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void dataMaximumUsesValueEqualityAndBothPremises(Annotation mode) throws Exception {
        String schema = ":age a owl:DatatypeProperty . :Student rdfs:subClassOf [ owl:onProperty :age ; owl:maxCardinality 1 ] .";
        var bad = run(schema, facts(type("alice", "Student"), .7, number("alice", "age", "21"), .4,
                number("alice", "age", "22"), .5), mode).engine;
        assertEquals(.86, bad.consistency(), 1e-12);
        assertEquals((.4 - .14) / .86, bad.conditionalProbability(number("alice", "age", "21")).orElseThrow(), 1e-12);
        var equal = run(schema, facts(type("alice", "Student"), 1., number("alice", "age", "21"), .4,
                number("alice", "age", "021"), .5), mode).engine;
        assertEquals(1, equal.consistency(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void qualifiedDataMaximumAndRangeUseValues(Annotation mode) throws Exception {
        String schema = ":age a owl:DatatypeProperty . :Student rdfs:subClassOf [ owl:onProperty :age ; owl:maxQualifiedCardinality 1 ; owl:onDataRange xsd:integer ] .";
        var run = run(schema, facts(type("alice", "Student"), 1., number("alice", "age", "21"), .4,
                number("alice", "age", "22"), .5, text("alice", "age", "unknown"), .6), mode);
        assertEquals(.8, run.engine.consistency(), 1e-12);
        var range = run(":age a owl:DatatypeProperty ; rdfs:range xsd:integer .",
                facts(number("alice", "age", "21"), .4, text("alice", "age", "21"), .5), mode).engine;
        assertEquals(.5, range.consistency(), 1e-12);
        assertTrue(org.probmat.rete.OwlRlBuiltins.inRange(NodeFactory.createLiteralDT("21.0", XSDDatatype.XSDdecimal), XSDDatatype.XSDinteger.getURI()));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void dataExistentialUniversalAndLiteralConstant(Annotation mode) throws Exception {
        String schema = ":age a owl:DatatypeProperty . [ owl:onProperty :age ; owl:someValuesFrom xsd:integer ] rdfs:subClassOf :Person . "
                + ":Person rdfs:subClassOf [ owl:onProperty :status ; owl:hasValue \"active\" ] . :status a owl:DatatypeProperty .";
        var result = run(schema, facts(number("alice", "age", "21"), .4), mode).engine;
        assertEquals(.4, result.probability(type("alice", "Person")), 1e-12);
        assertEquals(.4, result.probability(text("alice", "status", "active")), 1e-12);
        var universal = run(":age a owl:DatatypeProperty . :Person rdfs:subClassOf [ owl:onProperty :age ; owl:allValuesFrom xsd:integer ] .",
                facts(type("alice", "Person"), .7, text("alice", "age", "bad"), .5), mode).engine;
        assertEquals(.65, universal.consistency(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void literalConstantsMatchEquivalentValues(Annotation mode) throws Exception {
        Triple decimal = Triple.create(uri("alice"), uri("age"), NodeFactory.createLiteralDT("21.0", XSDDatatype.XSDdecimal));
        var result = run(":age a owl:DatatypeProperty . [ owl:onProperty :age ; owl:hasValue 21 ] rdfs:subClassOf :Eligible .",
                facts(decimal, .4), mode).engine;
        assertEquals(.4, result.probability(type("alice", "Eligible")), 1e-12);
        var head = run(":Student rdfs:subClassOf [ owl:onProperty :age ; owl:hasValue 21 ], [ owl:onProperty :label ; owl:hasValue \"student\"@en ] .",
                facts(type("alice", "Student"), .5), mode).engine;
        assertEquals(.5, head.probability(number("alice", "age", "21")), 1e-12);
        Triple language = Triple.create(uri("alice"), uri("label"), NodeFactory.createLiteralLang("student", "en"));
        assertEquals(.5, head.probability(language), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void explicitNegativeAssertionIsNotClosedWorldNegation(Annotation mode) throws Exception {
        String schema = ":takes a owl:ObjectProperty . [] a owl:NegativePropertyAssertion ; owl:sourceIndividual :alice ; owl:assertionProperty :takes ; owl:targetIndividual :database .";
        var result = run(schema, facts(triple("alice", "takes", "database"), .4, triple("bob", "takes", "database"), .5), mode).engine;
        assertEquals(.6, result.consistency(), 1e-12);
        assertEquals(0, result.conditionalProbability(triple("alice", "takes", "database")).orElseThrow(), 1e-12);
        assertEquals(.5, result.conditionalProbability(triple("bob", "takes", "database")).orElseThrow(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void complexAssertionAndEnumerationAreNotIgnored(Annotation mode) throws Exception {
        var assertion = run(":alice a [ owl:onProperty :takes ; owl:allValuesFrom :Course ] .",
                facts(triple("alice", "takes", "database"), .4), mode).engine;
        assertEquals(.4, assertion.probability(type("database", "Course")), 1e-12);
        var enumeration = run("[ owl:oneOf (:alice :bob) ] rdfs:subClassOf :Student .", Map.of(), mode).engine;
        assertEquals(1, enumeration.probability(type("alice", "Student")), 1e-12);
        assertEquals(1, enumeration.probability(type("bob", "Student")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void inverseExpressionAndComplexKey(Annotation mode) throws Exception {
        var inverse = run("[ owl:onProperty [ owl:inverseOf :teaches ] ; owl:someValuesFrom :Professor ] rdfs:subClassOf :Course .",
                facts(triple("bob", "teaches", "database"), .5, type("bob", "Professor"), .8), mode).engine;
        assertEquals(.4, inverse.probability(type("database", "Course")), 1e-12);
        var key = run(":id a owl:DatatypeProperty . [ owl:intersectionOf (:Student :Employee) ] owl:hasKey (:id) .",
                facts(type("alice", "Student"), 1., type("alicia", "Student"), 1., type("alice", "Employee"), .8,
                        type("alicia", "Employee"), 1., number("alice", "id", "7"), .4, number("alicia", "id", "07"), .5), mode).engine;
        assertEquals(.16, key.probability(Triple.create(uri("alice"), OWL.sameAs.asNode(), uri("alicia"))), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void externalNamespaceKeepsItsIri(Annotation mode) throws Exception {
        Triple answer = Triple.create(uri("alice"), RDF.type.asNode(), NodeFactory.createURI("urn:outside:Person"));
        var result = run(":Student rdfs:subClassOf <urn:outside:Person> .", facts(type("alice", "Student"), .5), mode);
        assertEquals(PlanSet.Kind.SAFE, result.plans.relations().get("urn:outside:Person").kind());
        assertEquals(.5, result.engine.probability(answer), 1e-12);
        var colon = run(":Student rdfs:subClassOf :staff:Person .", facts(type("alice", "Student"), .5), mode).engine;
        assertEquals(.5, colon.probability(type("alice", "staff:Person")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void mixedPlanningChecksEqualityWithoutDisablingUnrelatedPlans(Annotation mode) throws Exception {
        String schema = ":head a owl:FunctionalProperty . :Professor a owl:Class . :learnsFrom owl:propertyChainAxiom (:takes :taughtBy) . "
                + ":requires a owl:TransitiveProperty . :Qualified rdfs:subClassOf :Professor . "
                + "[ owl:onProperty :takes ; owl:someValuesFrom [ owl:onProperty :pairedWith ; owl:someValuesFrom owl:Thing ] ] rdfs:subClassOf :TakesPairedCourse . "
                + ":pairedWith a owl:SymmetricProperty .";
        var result = run(schema, facts(triple("dept", "head", "alice"), .4, triple("dept", "head", "alicia"), .5,
                type("alice", "Professor"), .8, triple("carol", "takes", "database"), .5, triple("database", "taughtBy", "bob"), .8,
                triple("database", "pairedWith", "lab"), .6), mode);
        assertEquals(PlanSet.Kind.GUARDED, result.plans.relations().get("learnsFrom").kind());
        assertEquals(PlanSet.Kind.CLOSURE, result.plans.relations().get("requires").kind());
        Triple answer = triple("carol", "learnsFrom", "bob");
        assertTrue(result.engine.guardHolds(answer));
        assertEquals(.4, result.engine.probability(answer), 1e-12);
        assertEquals(.3, result.engine.probability(type("carol", "TakesPairedCourse")), 1e-12);
        assertFalse(result.engine.guardHolds(type("alicia", "Professor")));
        assertEquals(.16, result.engine.probability(type("alicia", "Professor")), 1e-12);
        assertEquals(.4, result.engine.probability(result.engine.lineageDnf(answer)), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void equalityGuardRetainsAdditionalProofsAndPredicateAliases(Annotation mode) throws Exception {
        Triple samePerson = Triple.create(uri("alice"), OWL.sameAs.asNode(), uri("alicia"));
        Triple sameProperty = Triple.create(uri("takes"), OWL.sameAs.asNode(), uri("enrolled"));
        var result = run(":Professor a owl:Class . :takes a owl:ObjectProperty . :enrolled a owl:ObjectProperty .",
                facts(samePerson, .2, type("alice", "Professor"), .8, type("alicia", "Professor"), .6,
                        sameProperty, .2, triple("bob", "enrolled", "database"), .8, triple("bob", "takes", "database"), .5), mode).engine;
        assertFalse(result.guardHolds(type("alicia", "Professor")));
        assertEquals(.664, result.probability(type("alicia", "Professor")), 1e-12);
        assertFalse(result.guardHolds(triple("bob", "takes", "database")));
        assertEquals(.58, result.probability(triple("bob", "takes", "database")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void inversionGuardStillFallsBackWhenBothEndsAreSelected(Annotation mode) throws Exception {
        String schema = "owl:Thing a owl:Class . :pairedWith a owl:SymmetricProperty . "
                + "[ owl:onProperty :takes ; owl:someValuesFrom [ owl:onProperty :pairedWith ; owl:someValuesFrom owl:Thing ] ] rdfs:subClassOf :TakesPairedCourse .";
        var engine = run(schema, facts(triple("alice", "takes", "c1"), .5, triple("alice", "takes", "c2"), .5,
                triple("c1", "pairedWith", "c2"), .5), mode).engine;
        Triple answer = type("alice", "TakesPairedCourse");
        assertFalse(engine.guardHolds(answer));
        assertEquals(.375, engine.probability(answer), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void independentClosureDoesNotExpandTheGlobalLineage(Annotation mode) throws Exception {
        var result = run("owl:Thing a owl:Class . :direct rdfs:subPropertyOf :requires . :requires a owl:TransitiveProperty .",
                facts(triple("a", "direct", "b"), .5, triple("b", "direct", "c"), .8), mode);
        Triple answer = triple("a", "requires", "c");
        assertEquals(PlanSet.Kind.CLOSURE, result.plans.relations().get("requires").kind());
        assertEquals(.4, result.engine.closureReliability(answer).orElseThrow(), 1e-12);
        assertEquals(.4, result.engine.probability(answer), 1e-12);
        assertEquals(1, result.engine.consistency(), 1e-12);
        assertEquals(0, result.engine.timings().get("lineage_s"));
        assertEquals(.4, result.engine.probability(result.engine.lineageDnf(answer)), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void extraRecursiveRulesCannotUseIndependentClosure(Annotation mode) throws Exception {
        var result = run("owl:Thing a owl:Class . :requires a owl:TransitiveProperty ; owl:propertyChainAxiom (:requires :next) .",
                facts(triple("a", "requires", "b"), .5, triple("b", "next", "c"), .8), mode);
        Triple answer = triple("a", "requires", "c");
        assertTrue(result.engine.closureReliability(answer).isEmpty());
        assertEquals(.4, result.engine.probability(answer), 1e-12);
    }

    @Test
    void unsupportedPositiveExistentialAssertionFailsExplicitly() {
        assertThrows(IllegalArgumentException.class, () -> run(":alice a [ owl:onProperty :takes ; owl:someValuesFrom :Course ] .",
                Map.of(), Annotation.A));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void datatypeDefinitionsAndValueFamilies(Annotation mode) throws Exception {
        String schema = ":Age a rdfs:Datatype ; owl:equivalentClass [ a rdfs:Datatype ; owl:intersectionOf (xsd:integer xsd:nonNegativeInteger) ] . "
                + ":age a owl:DatatypeProperty ; rdfs:range :Age .";
        assertEquals(.6, run(schema, facts(number("alice", "age", "-1"), .4, number("bob", "age", "21"), .5), mode).engine.consistency(), 1e-12);
        String namedRange = ":Age a rdfs:Datatype ; owl:intersectionOf (xsd:integer xsd:nonNegativeInteger) . :age a owl:DatatypeProperty ; rdfs:range :Age .";
        assertEquals(.6, run(namedRange, facts(number("alice", "age", "-1"), .4), mode).engine.consistency(), 1e-12);
        Triple positive = Triple.create(uri("alice"), uri("score"), NodeFactory.createLiteralDT("+0", XSDDatatype.XSDfloat));
        Triple negative = Triple.create(uri("alice"), uri("score"), NodeFactory.createLiteralDT("-0", XSDDatatype.XSDfloat));
        assertEquals(.8, run(":score a owl:DatatypeProperty, owl:FunctionalProperty .", facts(positive, .4, negative, .5), mode).engine.consistency(), 1e-12);
        Triple string = text("alice", "status", "active");
        Triple token = Triple.create(uri("alice"), uri("status"), NodeFactory.createLiteralDT("active", XSDDatatype.XSDtoken));
        assertEquals(1, run(":status a owl:DatatypeProperty, owl:FunctionalProperty .", facts(string, .4, token, .5), mode).engine.consistency(), 1e-12);
        assertFalse(org.probmat.rete.OwlRlBuiltins.inRange(NodeFactory.createLiteralDT("21", XSDDatatype.XSDdouble), XSDDatatype.XSDinteger.getURI()));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    void equivalentDateTimeKeyValuesRetainIndependentEvents(Annotation mode) throws Exception {
        Triple a = Triple.create(uri("alice"), uri("time"), NodeFactory.createLiteralDT("2020-01-01T10:00:00Z", XSDDatatype.XSDdateTime));
        Triple b = Triple.create(uri("alicia"), uri("time"), NodeFactory.createLiteralDT("2020-01-01T11:00:00+01:00", XSDDatatype.XSDdateTime));
        var engine = run(":Student owl:hasKey (:time) . :time a owl:DatatypeProperty .",
                facts(type("alice", "Student"), 1., type("alicia", "Student"), 1., a, .4, b, .5), mode).engine;
        assertEquals(.2, engine.probability(Triple.create(uri("alice"), OWL.sameAs.asNode(), uri("alicia"))), 1e-12);
    }

    @Test
    void importCyclesArePinnedAndCatalogsResolveExternalIris() throws Exception {
        Path root = temporary.resolve("root.ttl"), child = temporary.resolve("child.ttl");
        Files.writeString(root, PREFIXES + ":ontology owl:imports <child.ttl> . :Student rdfs:subClassOf :Person .");
        Files.writeString(child, PREFIXES + ":ontology owl:imports <root.ttl> . :Person rdfs:subClassOf <urn:external:Agent> .");
        Path output = temporary.resolve("imported");
        PlanGenerator.generate(root, output);
        assertTrue(PlanSet.read(output).relations().containsKey("urn:external:Agent"));
        assertTrue(Files.exists(output.resolve("input-0.ttl")));
        assertTrue(Files.exists(output.resolve("input-1.ttl")));
        assertFalse(Files.readString(output.resolve("tbox.ttl")).contains("owl:imports"));
        Files.writeString(root, PREFIXES + ":ontology owl:imports <urn:catalog:child> .");
        Files.writeString(child, PREFIXES + ":Person a owl:Class .");
        assertThrows(IllegalArgumentException.class, () -> PlanGenerator.generate(root, temporary.resolve("unresolved")));
        PlanGenerator.generate(root, temporary.resolve("catalog"), Map.of("urn:catalog:child", child));
        assertTrue(PlanSet.read(temporary.resolve("catalog")).relations().containsKey("Person"));
        Files.writeString(output.resolve("input-1.ttl"), "changed");
        assertThrows(IllegalArgumentException.class, () -> PlanSet.read(output));
    }

    @Test
    void equalityVariantCannotBeReplacedSeparately() throws Exception {
        Path tbox = temporary.resolve("plain.ttl"), output = temporary.resolve("plain");
        Files.writeString(tbox, PREFIXES + ":Professor a owl:Class .");
        PlanGenerator.generate(tbox, output);
        var before = PlanSet.read(output);
        Files.writeString(output.resolve("equality-rules.jena"), "");
        assertThrows(IllegalArgumentException.class, before::withAboxEquality);
    }

    private static org.apache.jena.graph.Node uri(String name) { return NodeFactory.createURI(NS + name); }
    private static Triple type(String subject, String clazz) { return Triple.create(uri(subject), RDF.type.asNode(), uri(clazz)); }
    private static Triple number(String subject, String property, String value) { return Triple.create(uri(subject), uri(property), NodeFactory.createLiteralDT(value, XSDDatatype.XSDinteger)); }
    private static Triple text(String subject, String property, String value) { return Triple.create(uri(subject), uri(property), NodeFactory.createLiteralString(value)); }
    private static Map<Triple, Double> facts(Object... pairs) {
        Map<Triple, Double> result = new LinkedHashMap<>();
        for (int i = 0; i < pairs.length; i += 2) result.put((Triple)pairs[i], (Double)pairs[i + 1]);
        return result;
    }
}
