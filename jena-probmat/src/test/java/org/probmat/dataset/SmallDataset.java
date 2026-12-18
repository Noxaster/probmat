package org.probmat.dataset;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.net.URISyntaxException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Stream;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.vocabulary.RDF;
import org.probmat.io.AnnotatedGraph;
import org.probmat.prob.Dnf;

/**
 * Read access to the snapshot of the ProbMat small synthetic dataset in {@code src/test/resources/probmat-small}.
 * Only numbers, ids, lineages, plans and tags are read; the free-text fields {@code note} and {@code title} are not.
 */
public final class SmallDataset {
    public static final String EX = "http://ex.org/o#";
    public static final Node BOT = NodeFactory.createURI(EX + "_bot");
    public static final Triple BOTTOM = Triple.create(BOT, BOT, BOT);

    private static Path root;

    private SmallDataset() {}

    public static synchronized Path root() {
        if (root == null) {
            try {
                root = Path.of(SmallDataset.class.getResource("/probmat-small/manifest.json").toURI()).getParent();
            } catch (URISyntaxException e) {
                throw new IllegalStateException(e);
            }
        }
        return root;
    }

    /** All instances in manifest order. */
    public static List<Instance> instances() {
        List<Instance> out = new ArrayList<>();
        for (JsonValue v : read(root().resolve("manifest.json")).getAsArray()) {
            JsonObject m = v.getAsObject();
            out.add(new Instance(m.get("family").getAsString().value(), m.get("instance").getAsString().value()));
        }
        return out;
    }

    /** The instances of the given families, for parameterized tests. */
    public static Stream<Instance> instances(String... families) {
        Set<String> keep = Set.of(families);
        return instances().stream().filter(i -> families.length == 0 || keep.contains(i.family()));
    }

    public static List<Rule> rules(String family) {
        Path generated = root().getParent().resolve("probmat-small-plans").resolve(family).resolve("rules.jena");
        return Rule.parseRules(text(generated));
    }

    public static Path familyDir(String family) {
        return root().resolve(family);
    }

    static JsonValue read(Path p) {
        return JSON.parseAny(text(p));
    }

    static String text(Path p) {
        try {
            return Files.readString(p);
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    /** A fact of the dataset as [relation, arguments...] turned into a triple. */
    public static Triple triple(JsonArray fact) {
        String rel = fact.get(0).getAsString().value();
        if (rel.equals("Bot")) {
            return BOTTOM;
        }
        Node s = NodeFactory.createURI(EX + fact.get(1).getAsString().value());
        if (fact.size() == 2) {
            return Triple.create(s, RDF.type.asNode(), NodeFactory.createURI(EX + rel));
        }
        return Triple.create(s, NodeFactory.createURI(EX + rel), NodeFactory.createURI(EX + fact.get(2).getAsString().value()));
    }

    /** A probability written as an exact fraction such as "423/533" or "1". */
    public static double fraction(String s) {
        int slash = s.indexOf('/');
        if (slash < 0) {
            return Double.parseDouble(s);
        }
        return Double.parseDouble(s.substring(0, slash)) / Double.parseDouble(s.substring(slash + 1));
    }

    public record Instance(String family, String name) {
        public Path dir() {
            return root().resolve(family).resolve(name);
        }

        public Path abox() {
            return dir().resolve("abox.ttl");
        }

        public Truth truth() {
            return Truth.read(dir().resolve("truth.json"));
        }

        @Override
        public String toString() {
            return family + "/" + name;
        }
    }

    /** One fact of truth.json. Lineage clauses are sets of asserted fact ids. */
    public record Fact(Triple triple, String relation, boolean asserted, boolean derived, String plan,
                       String conditioning, Boolean guardHolds, double pr, Double prCond, double prOrBot,
                       boolean readOnce, List<Set<String>> lineage, List<Set<String>> lineageUncertain) {}

    /** The reference answers of one instance. */
    public record Truth(Map<String, Triple> aboxIds, Map<Triple, Double> aboxProb, double prCons, boolean botInMaterialization,
                        double prBot, List<Set<String>> botLineage, List<Set<String>> botLineageUncertain,
                        Map<Triple, Fact> facts, Set<String> tags) {
        static Truth read(Path p) {
            JsonObject t = SmallDataset.read(p).getAsObject();
            Map<String, Triple> ids = new LinkedHashMap<>();
            Map<Triple, Double> prob = new LinkedHashMap<>();
            for (JsonValue v : t.get("abox").getAsArray()) {
                JsonObject a = v.getAsObject();
                Triple tr = triple(a.get("fact").getAsArray());
                ids.put(a.get("id").getAsString().value(), tr);
                prob.put(tr, fraction(a.get("prob").getAsString().value()));
            }
            Map<Triple, Fact> facts = new LinkedHashMap<>();
            for (JsonValue v : t.get("facts").getAsArray()) {
                JsonObject f = v.getAsObject();
                JsonArray fa = f.get("fact").getAsArray();
                Triple tr = triple(fa);
                JsonValue g = f.get("guard_holds");
                JsonValue pc = f.get("pr_cond");
                facts.put(tr, new Fact(tr, fa.get(0).getAsString().value(), f.get("asserted").getAsBoolean().value(),
                        f.get("derived").getAsBoolean().value(), f.get("plan").getAsString().value(),
                        f.get("conditioning").getAsString().value(),
                        g == null || g.isNull() ? null : g.getAsBoolean().value(),
                        fraction(f.get("pr").getAsString().value()),
                        pc == null || pc.isNull() ? null : fraction(pc.getAsString().value()),
                        fraction(f.get("pr_or_bot").getAsString().value()),
                        f.get("read_once").getAsBoolean().value(),
                        clauses(f.get("lineage").getAsArray()), clauses(f.get("lineage_uncertain").getAsArray())));
            }
            JsonObject bot = t.get("bot").getAsObject();
            Set<String> tags = new TreeSet<>();
            for (JsonValue v : t.get("tags").getAsArray()) {
                tags.add(v.getAsString().value());
            }
            return new Truth(ids, prob, fraction(t.get("pr_cons").getAsString().value()),
                    bot.get("in_materialization").getAsBoolean().value(), fraction(bot.get("pr").getAsString().value()),
                    clauses(bot.get("lineage").getAsArray()), clauses(bot.get("lineage_uncertain").getAsArray()), facts, tags);
        }

        /** The ids of the asserted facts, keyed by triple. */
        public Map<Triple, String> idOf() {
            Map<Triple, String> out = new HashMap<>();
            aboxIds.forEach((id, tr) -> out.put(tr, id));
            return out;
        }
    }

    /**
     * The DNF with its certain variables set to true, minimized. A certain fact holds in every world, so this is the
     * same event; truth.json gives it as {@code lineage_uncertain}. The closure plan removes the certain facts from its
     * edge lineages and the other plans keep them, so a lineage of the engine is compared with the truth in this form.
     */
    public static Dnf withoutCertain(Dnf d, AnnotatedGraph abox) {
        List<BitSet> terms = new ArrayList<>();
        for (BitSet t : d.terms()) {
            BitSet c = (BitSet) t.clone();
            for (int i = t.nextSetBit(0); i >= 0; i = t.nextSetBit(i + 1)) {
                if (abox.isCertain(d.variables().get(i))) {
                    c.clear(i);
                }
            }
            terms.add(c);
        }
        return Dnf.of(d.variables(), terms);
    }

    private static List<Set<String>> clauses(JsonArray a) {
        List<Set<String>> out = new ArrayList<>();
        for (JsonValue c : a) {
            Set<String> s = new TreeSet<>();
            for (JsonValue id : c.getAsArray()) {
                s.add(id.getAsString().value());
            }
            out.add(s);
        }
        return out;
    }
}
