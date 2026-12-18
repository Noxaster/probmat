package org.probmat.planner;

import static org.junit.jupiter.api.Assertions.*;
import static org.probmat.planner.TestOwl2BenchCompatibility.*;
import static org.probmat.planner.TestTBoxCompiler.*;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.Map;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

/** Constructs of published ontologies: punning, several namespaces, other syntaxes, and rule-expressible axioms outside OWL 2 RL. */
public class TestOntologyConstructs {
    @TempDir Path temp;
    private final Map<PlanSet, Path> directories = new java.util.IdentityHashMap<>();

    private static Node iri(String name) { return NodeFactory.createURI(name.contains(":") ? name : NS + name); }
    private static Triple type(String subject, String type) { return Triple.create(iri(subject), RDF.type.asNode(), iri(type)); }
    private static Triple edge(String subject, String property, String object) { return Triple.create(iri(subject), iri(property), iri(object)); }

    private static Map<Triple, Double> facts(Object... pairs) {
        Map<Triple, Double> out = new LinkedHashMap<>();
        for (int i = 0; i < pairs.length; i += 2) out.put((Triple)pairs[i], (Double)pairs[i + 1]);
        return out;
    }

    private PlanSet plans(String file, String text) throws Exception {
        Path dir = Files.createTempDirectory(temp, "case-");
        Files.writeString(dir.resolve(file), text);
        PlanGenerator.generate(dir.resolve(file), dir.resolve("plans"));
        PlanSet plans = PlanSet.read(dir.resolve("plans"));
        assertTrue(plans.verifiedBundle());
        directories.put(plans, dir.resolve("plans"));
        return plans;
    }

    private ProbMatEngine engine(PlanSet plans, Map<Triple, Double> facts, Annotation mode) throws Exception {
        var graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((t, p) -> annotate(graph, t, p, mode));
        return new ProbMatEngine(plans, AnnotatedGraph.of(graph, AnnotatedGraph.PROB),
                Rule.parseRules(Files.readString(directories.get(plans).resolve("rules.jena"))));
    }

    private ProbMatEngine engine(String tbox, Map<Triple, Double> facts, Annotation mode) throws Exception {
        return engine(plans("tbox.ttl", PREFIXES + tbox), facts, mode);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void aNameUsedAsClassAndAsPropertyGivesTwoRelations(Annotation mode) throws Exception {
        PlanSet plans = plans("tbox.ttl", PREFIXES + ":Name a owl:Class ; rdfs:subClassOf :Label . :latinName rdfs:subPropertyOf :Name . "
                + ":Name rdfs:domain :Named .");
        var asClass = plans.relations().get("Name" + RuleModel.CLASS_PUN);
        var asProperty = plans.relations().get("Name");
        assertEquals(1, asClass.arity());
        assertEquals(2, asProperty.arity());
        assertEquals(NS + "Name", asClass.node().getURI());
        assertEquals(asClass.node(), asProperty.node());
        var facts = facts(edge("rosa", "latinName", "canina"), .5, type("title", "Name"), .4, edge("rosa", "Name", "rose"), .2);
        var engine = engine(plans, facts, mode);
        assertSame(asClass, engine.planFor(type("title", "Name")));
        assertSame(asProperty, engine.planFor(edge("rosa", "Name", "canina")));
        assertEquals(.4, engine.probability(type("title", "Name")), 1e-12);
        assertEquals(.4, engine.probability(type("title", "Label")), 1e-12);
        assertEquals(.5, engine.probability(edge("rosa", "Name", "canina")), 1e-12);
        // The property, not the class, has the domain: two independent Name edges of rosa.
        assertEquals(1 - .5 * .8, engine.probability(type("rosa", "Named")), 1e-12);
        assertFalse(engine.graph().contains(type("rosa", "Label")));
        assertFalse(engine.graph().contains(type("title", "Named")));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void selfRestrictionsReadAndProduceLoops(Annotation mode) throws Exception {
        var facts = facts(edge("ann", "likes", "ann"), .5, edge("ann", "likes", "bob"), .7, type("carl", "Selfish"), .3,
                edge("carl", "helps", "carl"), .2);
        var engine = engine("[ a owl:Restriction ; owl:onProperty :likes ; owl:hasSelf true ] rdfs:subClassOf :Narcissist . "
                + ":Selfish rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :helps ; owl:hasSelf true ] .", facts, mode);
        assertEquals(.5, engine.probability(type("ann", "Narcissist")), 1e-12);
        assertFalse(engine.graph().contains(type("bob", "Narcissist")));
        assertEquals(1 - .7 * .8, engine.probability(edge("carl", "helps", "carl")), 1e-12);
        assertEquals(1, engine.consistency(), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void reflexivePropertiesHoldForEveryIndividual(Annotation mode) throws Exception {
        var facts = facts(edge("ann", "knows", "bob"), .5, type("carl", "Person"), .25);
        var engine = engine(":knows a owl:ReflexiveProperty ; rdfs:domain :Agent .", facts, mode);
        for (String individual : new String[] {"ann", "bob", "carl"}) {
            assertEquals(1, engine.probability(edge(individual, "knows", individual)), 1e-12, individual);
            assertEquals(1, engine.probability(type(individual, "Agent")), 1e-12, individual);
        }
        assertEquals(.5, engine.probability(edge("ann", "knows", "bob")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void bottomPropertiesAreEmptyAndTopPropertiesAddNothing(Annotation mode) throws Exception {
        var facts = facts(edge("ann", "impossible", "bob"), .3, edge("ann", "likes", "bob"), .6);
        var engine = engine(":impossible rdfs:subPropertyOf owl:bottomObjectProperty . :likes rdfs:subPropertyOf owl:topObjectProperty .",
                facts, mode);
        assertEquals(.7, engine.consistency(), 1e-12);
        assertEquals(0, engine.conditionalProbability(edge("ann", "impossible", "bob")).orElseThrow(), 1e-12);
        assertEquals(.6, engine.conditionalProbability(edge("ann", "likes", "bob")).orElseThrow(), 1e-12);
        assertThrows(IllegalArgumentException.class, () -> compile("owl:topObjectProperty rdfs:subPropertyOf :likes ."));
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void aDatatypeWithoutDefinitionConstrainsNothing(Annotation mode) throws Exception {
        Triple age = Triple.create(iri("ann"), iri("age"), NodeFactory.createLiteralDT("3", XSDDatatype.XSDinteger));
        var engine = engine(":age a owl:DatatypeProperty ; rdfs:range <http://ex.org/datatype/years> ; rdfs:domain :Aged . "
                + "<http://ex.org/datatype/years> a rdfs:Datatype .", facts(age, .5), mode);
        assertEquals(1, engine.consistency(), 1e-12);
        assertEquals(.5, engine.probability(type("ann", "Aged")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void relationsOfSeveralNamespacesAndDelimitersInIris(Annotation mode) throws Exception {
        String other = "http://other.example/vocab/Person", comma = NS + "Athlete,_CareerStation";
        PlanSet plans = plans("tbox.ttl", PREFIXES + "<" + other + "> rdfs:subClassOf :Agent . <" + comma + "> rdfs:subClassOf <" + other + "> . "
                + "<" + NS + "member(of)> rdfs:domain <" + comma + "> .");
        String rules = Files.readString(directories.get(plans).resolve("rules.jena"));
        assertTrue(rules.contains("probmatIri("));
        assertEquals(other, plans.relations().get(other).node().getURI());
        var facts = facts(type("ann", comma), .5, edge("bob", NS + "member(of)", "team"), .25, type("ann", other), .5);
        var engine = engine(plans, facts, mode);
        assertEquals(.75, engine.probability(type("ann", other)), 1e-12);
        assertEquals(.75, engine.probability(type("ann", "Agent")), 1e-12);
        assertEquals(.25, engine.probability(type("bob", comma)), 1e-12);
        assertEquals(.25, engine.probability(type("bob", "Agent")), 1e-12);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void datatypeTestsKeepLiftedPlansAndAgreeWithRecordedLineage(Annotation mode) throws Exception {
        String integer = "<http://www.w3.org/2001/XMLSchema#integer>";
        PlanSet plans = plans("tbox.ttl", PREFIXES + ":age a owl:DatatypeProperty, owl:FunctionalProperty ; rdfs:range " + integer
                + " ; rdfs:domain :Aged . :nick a owl:DatatypeProperty ; rdfs:subPropertyOf :label . :label a owl:DatatypeProperty . "
                + ":Aged rdfs:subClassOf :Person . :Person owl:disjointWith :Robot . :knows rdfs:domain :Person . "
                + "[ a owl:Restriction ; owl:onProperty :age ; owl:someValuesFrom " + integer + " ] rdfs:subClassOf :Adult .");
        // Datatype tests are contradictions of single facts: they need no equality and leave the other plans lifted.
        assertFalse(plans.fullLineage());
        for (String relation : new String[] {"age", "nick", "label", "Aged", "Person", "Robot", "knows"}) {
            assertEquals(PlanSet.Kind.SAFE, plans.relations().get(relation).kind(), relation);
        }
        assertEquals(PlanSet.Kind.LINEAGE, plans.relations().get("Adult").kind());
        java.util.function.BiFunction<String, String, Node> literal = (text, type) ->
                NodeFactory.createLiteralDT(text, org.apache.jena.datatypes.TypeMapper.getInstance().getSafeTypeByName(XSDDatatype.XSD + "#" + type));
        var facts = facts(Triple.create(iri("ann"), iri("age"), literal.apply("3", "integer")), .5,
                Triple.create(iri("ann"), iri("age"), literal.apply("4", "integer")), .4,
                Triple.create(iri("bob"), iri("age"), literal.apply("old", "string")), .3,
                Triple.create(iri("ann"), iri("nick"), literal.apply("a", "string")), .6,
                edge("dan", "label", "ann"), .1, edge("carl", "knows", "ann"), .7, type("carl", "Robot"), .2);
        var engine = engine(plans, facts, mode);
        // Two ages of ann, a non-integer age, and carl as a person and a robot. The range test reads literals only,
        // so the individual given as a label of dan contradicts nothing.
        assertEquals(.8 * .7 * (1 - .7 * .2), engine.consistency(), 1e-12);
        assertEquals(1 - .5 * .6, engine.probability(type("ann", "Person")), 1e-12);
        assertEquals(1 - .5 * .6, engine.probability(type("ann", "Adult")), 1e-12);
        assertEquals(.3, engine.probability(type("bob", "Aged")), 1e-12);
        assertFalse(engine.graph().contains(type("bob", "Adult")));
        assertEquals(0, engine.conditionalProbability(Triple.create(iri("bob"), iri("age"), literal.apply("old", "string"))).orElseThrow(), 1e-12);
        assertEquals((.5 * .6 + .5 * .4) / .8, engine.conditionalProbability(type("ann", "Aged")).orElseThrow(), 1e-12);
        // The recorded bundle, used when the facts hold equalities, is the reference for every fact.
        PlanSet recorded = plans.withAboxEquality();
        assertTrue(recorded.fullLineage());
        var graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((t, p) -> annotate(graph, t, p, mode));
        var reference = new ProbMatEngine(recorded, AnnotatedGraph.of(graph, AnnotatedGraph.PROB), recorded.equalityRules());
        assertEquals(reference.consistency(), engine.consistency(), 1e-12);
        int compared = 0;
        for (Triple fact : engine.graph().find().toList()) {
            if (fact.getPredicate().getURI().startsWith("urn:probmat:") || fact.getSubject().isBlank() || fact.getSubject().isTripleTerm()) continue;
            if (plans.relationOf(fact) == null) continue;
            assertTrue(reference.graph().contains(fact), fact.toString());
            assertEquals(reference.probability(fact), engine.probability(fact), 1e-12, fact.toString());
            assertEquals(reference.conditionalProbability(fact).orElseThrow(), engine.conditionalProbability(fact).orElseThrow(), 1e-12, fact.toString());
            compared++;
        }
        assertTrue(compared >= 12, "compared " + compared);
    }

    @ParameterizedTest @EnumSource(Annotation.class)
    public void aLiteralOfAnUnknownDatatypeContradictsNoRangeOrFunctionality(Annotation mode) throws Exception {
        String dollar = "http://ex.org/datatype/usDollar", xsd = "http://www.w3.org/2001/XMLSchema#";
        java.util.function.BiFunction<String, String, Triple> budget = (who, text) -> Triple.create(iri(who), iri("budget"),
                NodeFactory.createLiteralDT(text, org.apache.jena.datatypes.TypeMapper.getInstance().getSafeTypeByName(
                        text.endsWith("$") ? dollar : xsd + "double")));
        // The facts are read first: Jena then holds a placeholder for the datatype, which is not a definition of it.
        var facts = facts(budget.apply("ann", "10$"), .5, budget.apply("ann", "10.0$"), .5, budget.apply("bob", "1.5"), .5,
                budget.apply("bob", "2.5"), .5, budget.apply("carl", "7$"), .5, budget.apply("carl", "7.0"), .5);
        PlanSet plans = plans("tbox.ttl", PREFIXES + ":budget a owl:DatatypeProperty, owl:FunctionalProperty ; rdfs:range <" + xsd + "double> ; "
                + "rdfs:domain :Funded . :cost a owl:DatatypeProperty ; rdfs:range <" + dollar + "> .");
        assertFalse(plans.fullLineage());
        var engine = engine(plans, facts, mode);
        // Only the two doubles of bob are provably different values; a dollar amount is provably neither a double nor another amount.
        assertEquals(.75, engine.consistency(), 1e-12);
        assertEquals(.75, engine.probability(type("ann", "Funded")), 1e-12);
        assertEquals(.5 / .75, engine.conditionalProbability(type("bob", "Funded")).orElseThrow(), 1e-12);
        var graph = GraphMemFactory.createDefaultGraph();
        facts.forEach((t, p) -> annotate(graph, t, p, mode));
        PlanSet recorded = plans.withAboxEquality();
        var reference = new ProbMatEngine(recorded, AnnotatedGraph.of(graph, AnnotatedGraph.PROB), recorded.equalityRules());
        assertEquals(.75, reference.consistency(), 1e-12);
    }

    @Test
    public void otherSyntaxesAndAMissingDefaultPrefix() throws Exception {
        String xml = """
                <rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"
                         xmlns:owl="http://www.w3.org/2002/07/owl#">
                  <owl:Ontology rdf:about="http://ex.org/o"/>
                  <owl:Class rdf:about="http://ex.org/o#Student"><rdfs:subClassOf rdf:resource="http://ex.org/o#Person"/></owl:Class>
                  <owl:Class rdf:about="http://other.example/Agent"/>
                </rdf:RDF>
                """;
        PlanSet fromXml = plans("ontology.owl", xml);
        assertEquals(NS, fromXml.namespace());
        assertEquals(NS + "Person", fromXml.relations().get("Person").node().getURI());
        assertTrue(fromXml.relations().containsKey("http://other.example/Agent"));
        assertTrue(Files.isRegularFile(directories.get(fromXml).resolve("input-0.rdf")));
        PlanSet fromTriples = plans("ontology.nt",
                "<http://ex.org/o#Student> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/o#Person> .\n");
        assertEquals("urn:probmat:ontology:", fromTriples.namespace());
        assertEquals(NS + "Person", fromTriples.relations().get(NS + "Person").node().getURI());
        var engine = engine(fromTriples, facts(type("ann", "Student"), .5), Annotation.A);
        assertEquals(.5, engine.probability(type("ann", "Person")), 1e-12);
        PlanSet turtle = plans("tbox.ttl", "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . <" + NS + "Student> rdfs:subClassOf <" + NS + "Person> .");
        assertEquals("urn:probmat:ontology:", turtle.namespace());
    }
}
