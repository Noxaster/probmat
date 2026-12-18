package org.probmat.query;

import java.io.IOException;
import java.nio.file.Path;

import org.apache.jena.graph.Graph;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.io.ProvenanceBundle;

/** Query access to replay snapshots and normal materialization provenance bundles. */
public final class QuerySnapshot {
    private QuerySnapshot() {}

    public record Loaded(ProbMatEngine engine, Graph metadata) {
        public MaterializedQuery query() {
            return new MaterializedQuery(engine, metadata, MaterializedQuery.Limits.defaults());
        }
    }

    public static void write(Path plans, AnnotatedGraph input, Path destination) throws IOException {
        ProvenanceBundle.writeReplay(plans, input, destination);
    }

    public static Loaded read(Path directory) throws IOException {
        var loaded = ProvenanceBundle.read(directory);
        return new Loaded(loaded.engine(), loaded.metadata());
    }
}
