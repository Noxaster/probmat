package org.probmat.engine;

import java.util.List;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.closure.TransitiveMaterializer;
import org.probmat.io.AnnotatedGraph;

/** Certainty is a logical consequence of probability-one premises. */
final class CertainMaterialization {
    record Result(AnnotatedGraph input, int fixedFacts) {}

    static Result prepare(AnnotatedGraph input, List<Rule> rules) {
        Graph seed = GraphMemFactory.createDefaultGraph();
        input.certain().forEach(seed::add);
        Graph fixed = materialize(rules, seed);
        seed.close();
        try {
            return new Result(input.withCertain(fixed.find().toList()), fixed.size());
        } finally { fixed.close(); }
    }

    private static Graph materialize(List<Rule> rules, Graph seed) {
        var materializer = new TransitiveMaterializer(rules, seed, null);
        var inf = materializer.run();
        Graph out = GraphMemFactory.createDefaultGraph();
        try { materializer.materialization().find().forEachRemaining(out::add); }
        finally { inf.close(); }
        return out;
    }
}
