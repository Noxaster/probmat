import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.InfGraph;
import org.apache.jena.reasoner.rulesys.GenericRuleReasoner;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.sparql.graph.GraphFactory;
import org.apache.jena.vocabulary.RDF;

/**
 * Checks the small dataset against stock Jena 5.5.0: every rules.jena parses, every abox.ttl parses as
 * RDF-star with one pm:prob annotation per asserted triple and the probability of truth.json, and
 * FORWARD_RETE materialization of the asserted triples equals materialization.nt.
 */
public final class JenaCheck {
    static final String EX = "http://ex.org/o#";
    static final String PROB = "http://ex.org/probmat#prob";
    static final String REIFIES = RDF.getURI() + "reifies";

    public static void main(String[] args) throws Exception {
        Path data = Path.of(args[0]);
        JsonArray manifest = JSON.parseAny(Files.readString(data.resolve("manifest.json"))).getAsArray();
        Map<String, List<Rule>> rulesByFamily = new HashMap<>();
        Map<String, Integer> forms = new TreeMap<>();
        int ok = 0, failed = 0;
        for (JsonValue v : manifest) {
            JsonObject m = v.getAsObject();
            String family = m.get("family").getAsString().value();
            String path = m.get("path").getAsString().value();
            List<Rule> rules = rulesByFamily.computeIfAbsent(family, f -> {
                try {
                    return Rule.parseRules(Files.readString(data.resolve(f).resolve("rules.jena")));
                } catch (Exception e) {
                    throw new RuntimeException(e);
                }
            });
            Path dir = data.resolve(path);
            Graph g = RDFDataMgr.loadGraph(dir.resolve("abox.ttl").toString());
            Graph asserted = GraphFactory.createDefaultGraph();
            Map<Node, Triple> reified = new HashMap<>();
            Map<Node, Double> reifierProb = new HashMap<>();
            Map<Triple, Double> prob = new HashMap<>();
            for (Triple t : g.find().toList()) {
                String p = t.getPredicate().getURI();
                if (p.equals(PROB)) {
                    double val = Double.parseDouble(t.getObject().getLiteralLexicalForm());
                    if (!validProbability(val)) {
                        throw new IllegalArgumentException("probability outside (0, 1]: " + t);
                    }
                    if (t.getSubject().isTripleTerm()) {
                        prob.put(t.getSubject().getTriple(), val);
                        forms.merge("triple term as subject", 1, Integer::sum);
                    } else {
                        reifierProb.put(t.getSubject(), val);
                    }
                } else if (p.equals(REIFIES)) {
                    reified.put(t.getSubject(), t.getObject().getTriple());
                } else {
                    asserted.add(t);
                }
            }
            for (Map.Entry<Node, Double> e : reifierProb.entrySet()) {
                prob.put(reified.get(e.getKey()), e.getValue());
                forms.merge("reifier with rdf:reifies", 1, Integer::sum);
            }

            StringBuilder err = new StringBuilder();
            JsonObject truth = JSON.parseAny(Files.readString(dir.resolve("truth.json"))).getAsObject();
            Set<Triple> abox = new HashSet<>();
            for (JsonValue a : truth.get("abox").getAsArray()) {
                JsonObject ao = a.getAsObject();
                Triple t = triple(ao.get("fact").getAsArray());
                abox.add(t);
                String[] pq = ao.get("prob").getAsString().value().split("/");
                double want = pq.length == 1 ? Double.parseDouble(pq[0])
                        : Double.parseDouble(pq[0]) / Double.parseDouble(pq[1]);
                Double got = prob.get(t);
                if (!validProbability(want) || got == null || !validProbability(got) || Math.abs(got - want) > 1e-12) {
                    err.append(" prob(" + t + ")=" + got + "≠" + want);
                }
            }
            Set<Triple> assertedSet = new HashSet<>(asserted.find().toList());
            if (!assertedSet.equals(abox)) err.append(" asserted triples differ from truth.json");
            if (prob.size() != abox.size()) err.append(" " + prob.size() + " annotations for " + abox.size() + " facts");

            GenericRuleReasoner reasoner = new GenericRuleReasoner(rules);
            reasoner.setMode(GenericRuleReasoner.FORWARD_RETE);
            InfGraph inf = reasoner.bind(asserted);
            inf.prepare();
            Set<Triple> mat = new HashSet<>(inf.find().toList());
            Set<Triple> want = new HashSet<>(RDFDataMgr.loadGraph(dir.resolve("materialization.nt").toString()).find().toList());
            if (!mat.equals(want)) {
                Set<Triple> extra = new HashSet<>(mat); extra.removeAll(want);
                Set<Triple> missing = new HashSet<>(want); missing.removeAll(mat);
                err.append(" materialization: " + extra.size() + " extra " + missing.size() + " missing " + extra + missing);
            }
            if (err.length() == 0) {
                ok++;
                System.out.printf("%-40s %3d triples  ok%n", path, mat.size());
            } else {
                failed++;
                System.out.printf("%-40s FAILED%s%n", path, err);
            }
        }
        System.out.println();
        System.out.println("annotation forms: " + forms);
        System.out.println(ok + " instances ok, " + failed + " failed, " + rulesByFamily.size() + " rule files parsed");
        if (failed > 0) System.exit(1);
    }

    private static boolean validProbability(double value) {
        return Double.isFinite(value) && value > 0 && value <= 1;
    }

    static Triple triple(JsonArray f) {
        String rel = f.get(0).getAsString().value();
        if (rel.equals("Bot")) {
            Node b = NodeFactory.createURI(EX + "_bot");
            return Triple.create(b, b, b);
        }
        Node s = NodeFactory.createURI(EX + f.get(1).getAsString().value());
        if (f.size() == 2) return Triple.create(s, RDF.type.asNode(), NodeFactory.createURI(EX + rel));
        return Triple.create(s, NodeFactory.createURI(EX + rel), NodeFactory.createURI(EX + f.get(2).getAsString().value()));
    }
}
