package org.probmat.query;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonNull;
import org.apache.jena.atlas.json.JsonNumber;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.riot.out.NodeFmtLib;
import org.probmat.io.AnnotatedGraph;

/** Creates replay snapshots and evaluates queries against them. */
public final class QueryCli {
    private QueryCli() {}

    public static void main(String[] args) throws IOException {
        if (args.length == 4 && args[0].equals("create")) {
            var input = RDFDataMgr.loadGraph(Path.of(args[2]).toUri().toString());
            try { QuerySnapshot.write(Path.of(args[1]), AnnotatedGraph.of(input, AnnotatedGraph.PROB), Path.of(args[3])); }
            finally { input.close(); }
            return;
        }
        if (args.length == 3 && args[0].equals("query")) {
            var snapshot = QuerySnapshot.read(Path.of(args[1]));
            JsonArray results = new JsonArray();
            for (var answer : snapshot.query().evaluate(Files.readString(Path.of(args[2])))) {
                JsonObject row = new JsonObject();
                JsonObject binding = new JsonObject();
                answer.bindings().forEach((name, node) -> binding.put(name, NodeFmtLib.strNT(node)));
                row.put("bindings", binding);
                row.put("pr", JsonNumber.value(answer.probability()));
                if (answer.conditioned().isPresent()) row.put("pr_given_cons", JsonNumber.value(answer.conditioned().getAsDouble()));
                else row.put("pr_given_cons", JsonNull.instance);
                results.add(row);
            }
            System.out.println(JSON.toString(results));
            return;
        }
        throw new IllegalArgumentException("Usage: QueryCli create <plans> <abox.ttl> <new-snapshot> | query <snapshot> <query.rq>");
    }
}
