package org.probmat.plan;

import java.util.LinkedHashMap;
import java.util.Map;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.query.Query;
import org.apache.jena.query.QueryExecution;
import org.apache.jena.query.QueryFactory;
import org.apache.jena.query.QuerySolution;
import org.apache.jena.query.ResultSet;
import org.apache.jena.rdf.model.Model;
import org.apache.jena.rdf.model.ModelFactory;
import org.apache.jena.vocabulary.RDF;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet.Relation;

/**
 * Runs the SPARQL query of a safe or guarded plan in ARQ over the annotated graph and returns the probability of
 * every answer. The queries read only the probability annotations of asserted triples, so they need no
 * materialization and no lineage.
 */
public final class SafePlans {
    private SafePlans() {}

    /** The probability of every answer of the relation's query, keyed by the triple of the answer. */
    public static Map<Triple, Double> run(Relation r, Graph annotated) {
        return run(r, AnnotatedGraph.of(annotated, AnnotatedGraph.PROB));
    }

    /** Uses the validated annotation map, independent of input representation and duplicate reifiers. */
    public static Map<Triple, Double> run(Relation r, AnnotatedGraph annotated) {
        if (r.query() == null) {
            throw new IllegalArgumentException(r.name() + " has no query");
        }
        Query q = QueryFactory.create(r.query());
        Model m = ModelFactory.createModelForGraph(annotated.planGraph());
        Map<Triple, Double> out = new LinkedHashMap<>();
        try (QueryExecution qe = QueryExecution.create(q, m)) {
            ProbabilityFunctions.install(qe.getContext());
            ResultSet rs = qe.execSelect();
            while (rs.hasNext()) {
                QuerySolution s = rs.next();
                Node a = s.get("a").asNode();
                Triple t = r.arity() == 1 ? Triple.create(a, RDF.type.asNode(), r.node())
                        : Triple.create(a, r.node(), s.get("c").asNode());
                double p = s.getLiteral("p").getDouble();
                Double old = out.put(t, p);
                if (old != null && Math.abs(old - p) > 1e-12) {
                    throw new IllegalStateException("two answers for " + t + ": " + old + " and " + p);
                }
            }
        }
        return out;
    }
}
