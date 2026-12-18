package org.probmat.planner;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.net.URI;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.apache.jena.rdf.model.ModelFactory;
import org.apache.jena.rdf.model.RDFNode;
import org.apache.jena.riot.Lang;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.riot.RDFFormat;
import org.apache.jena.riot.RDFParser;
import org.apache.jena.vocabulary.OWL;

/** Resolves a finite import closure from local files and an explicit IRI-to-file catalog. */
final class OntologySources {
    record Snapshot(byte[] compiled, Map<String, byte[]> documents, List<Map<String, Object>> inputs) {}

    static Snapshot read(Path root, Map<String, Path> catalog) throws IOException {
        URI start = root.toAbsolutePath().normalize().toUri();
        List<URI> pending = new ArrayList<>(List.of(start));
        Map<URI, byte[]> sources = new LinkedHashMap<>();
        var merged = ModelFactory.createDefaultModel();
        long bytes = 0;
        boolean turtle = true;
        List<String> extensions = new ArrayList<>();
        try {
            for (int i = 0; i < pending.size(); i++) {
                URI uri = pending.get(i).normalize();
                if (sources.containsKey(uri)) continue;
                if (sources.size() >= 256) throw new IllegalArgumentException("Ontology import closure exceeds 256 documents");
                Path file = catalog.get(uri.toString());
                if (file == null && uri.getScheme().equals("file")) file = Path.of(uri);
                if (file == null) throw new IllegalArgumentException("Import requires a local catalog entry: " + uri);
                if (Files.size(file) > (64L << 20) - bytes) throw new IllegalArgumentException("Ontology import closure exceeds 64 MiB");
                byte[] data = Files.readAllBytes(file);
                bytes += data.length;
                sources.put(uri, data);
                var model = ModelFactory.createDefaultModel();
                try {
                    Lang lang = org.apache.jena.riot.RDFLanguages.filenameToLang(file.getFileName().toString(), Lang.TURTLE);
                    if (!org.apache.jena.riot.RDFLanguages.isTriples(lang)) throw new IllegalArgumentException("Ontology must be a triples document: " + file);
                    turtle &= lang.equals(Lang.TURTLE);
                    extensions.add(lang.equals(Lang.TURTLE) ? "ttl" : lang.getFileExtensions().get(0));
                    RDFParser.create().source(new ByteArrayInputStream(data)).base(uri.toString()).lang(lang).parse(model);
                    if (i == 0) merged.setNsPrefixes(model.getNsPrefixMap());
                    model.listObjectsOfProperty(OWL.imports).toList().stream().map(n -> {
                        if (!n.isURIResource()) throw new IllegalArgumentException("Import must be an IRI: " + n);
                        return URI.create(n.asResource().getURI());
                    }).sorted().forEach(pending::add);
                    model.removeAll(null, OWL.imports, (RDFNode)null);
                    merged.add(model);
                } finally { model.close(); }
            }
            // Preserve the user's exact bytes when no imports were present and the document is Turtle.
            if (pending.size() == 1 && turtle) return new Snapshot(sources.get(start), Map.of(), List.of());
            ByteArrayOutputStream normalized = new ByteArrayOutputStream();
            RDFDataMgr.write(normalized, merged, RDFFormat.TURTLE_PRETTY);
            Map<String, byte[]> documents = new LinkedHashMap<>();
            List<Map<String, Object>> inputs = new ArrayList<>();
            int index = 0;
            for (var entry : sources.entrySet()) {
                String name = "input-" + index + "." + extensions.get(index++);
                documents.put(name, entry.getValue());
                inputs.add(RuleModel.object("iri", entry.getKey().toString(), "file", name,
                        "sha256", org.probmat.io.PlanBundle.sha256(entry.getValue())));
            }
            return new Snapshot(normalized.toByteArray(), documents, List.copyOf(inputs));
        } finally { merged.close(); }
    }
}
