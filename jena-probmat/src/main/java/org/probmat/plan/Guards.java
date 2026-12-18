package org.probmat.plan;

import java.util.LinkedHashSet;
import java.util.Set;
import java.util.function.Predicate;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.query.QueryExecution;
import org.apache.jena.query.QuerySolution;
import org.apache.jena.query.ResultSet;
import org.apache.jena.rdf.model.ModelFactory;
import org.probmat.plan.PlanSet.Relation;

/**
 * Data guards of guarded plans. A guarded plan is exact for an individual a when matches of its rewriting through two
 * different individuals at any projection share no uncertain fact. The star plan of a relation with an inversion
 * fails only when a links to both ends of one edge of the inverted property; the nested plan of a relation with
 * nesting fails only when two such matches meet in one fact. The guard query lists the candidates, and a query that
 * also reports the shared fact as ?fs ?fp ?fo drops the candidates whose shared fact is certain. The query runs on
 * the materialized graph, so that derived link and inverted triples count as well.
 */
public final class Guards {
    private Guards() {}

    /** The individuals that violate the guard of the relation, counting every shared fact as uncertain. */
    public static Set<Node> violators(Relation r, Graph materialized) {
        return violators(r, materialized, t -> false);
    }

    /** The individuals that violate the guard of the relation; a shared fact for which certain holds does not count. */
    public static Set<Node> violators(Relation r, Graph materialized, Predicate<Triple> certain) {
        if (r.guard() == null) {
            throw new IllegalArgumentException(r.name() + " has no guard");
        }
        Set<Node> out = new LinkedHashSet<>();
        try (QueryExecution qe = QueryExecution.create(r.guard().violatorsQuery(), ModelFactory.createModelForGraph(materialized))) {
            ResultSet rs = qe.execSelect();
            boolean shared = rs.getResultVars().contains("fs");
            while (rs.hasNext()) {
                QuerySolution q = rs.next();
                if (shared && q.contains("fs") && q.contains("fp") && q.contains("fo")
                        && certain.test(Triple.create(q.get("fs").asNode(), q.get("fp").asNode(), q.get("fo").asNode()))) {
                    continue;
                }
                out.add(q.get("a").asNode());
            }
        }
        return out;
    }
}
