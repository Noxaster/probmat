package org.probmat.plan;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.io.PlanBundle;

/**
 * The plans that {@code org.probmat.planner.PlanGenerator} compiled from a TBox: one plan
 * per relation, the SPARQL queries of the safe and guarded plans, the data guards, the groups of bottom and the
 * relations whose derivations the lineage recorder keeps.
 */
public final class PlanSet {
    public enum Kind { SAFE, GUARDED, LINEAGE, CLOSURE }

    /**
     * The data guard of an inversion or of nesting. An individual violates the guard of an inversion when it links to
     * both ends of an uncertain {@code inv} edge between two different individuals; the guard of nesting has no index
     * patterns, only its violators query, which also reports the shared fact.
     */
    public record Guard(String link, boolean outgoing, String inverted, String violatorsQuery) {}

    /**
     * A single-atom CQ of a minimized rewriting: a relation and its terms, {@code #a} and {@code #c} for the answer
     * and {@code ?name} for a variable.
     */
    public record Atom(String relation, List<String> terms) {}

    /**
     * @param atoms for a safe relation whose minimized rewriting has only single-atom CQs, those atoms; null otherwise
     */
    public record Relation(String name, Node node, int arity, Kind kind, String level, boolean transitive,
                           boolean symmetric, String query, Guard guard, List<String> touchedGroups, List<Atom> atoms) {
        /** Whether a triple belongs to this relation. */
        public boolean covers(Triple t) {
            if (arity == 1) {
                return RDF.type.asNode().equals(t.getPredicate()) && node.equals(t.getObject());
            }
            return node.equals(t.getPredicate());
        }
    }

    /**
     * One pattern of a data guard: an individual a violates it when a links to u through {@code linkU} and to v through
     * {@code linkV} (each from a to the other end when the direction is outgoing, and back otherwise) and u has an
     * edge of {@code inverted} to v.
     */
    public record GuardPattern(String linkU, boolean outgoingU, String linkV, boolean outgoingV, String inverted) {}

    /** A group of bottom: the indices of its rules in rules.jena, and whether its union of CQs is safe. */
    public record Group(String id, List<String> relations, boolean safe, List<Integer> bottomRules) {}

    private final String namespace;
    private final Map<String, Relation> relations;
    private final List<Group> groups;
    private final List<String> recorded;
    private final List<String> recordedForPlans;
    private final List<String> recordedForPlansLazyGuarded;
    private final Map<String, Path> planFiles;
    private final Map<String, List<GuardPattern>> guardPatterns;
    private final Set<String> unsatisfiable;
    private final Set<String> conditionOnLineage;
    private final String rulesDigest;
    private final boolean fullLineage;
    private final List<Triple> background;
    private Map<String, List<String>> equalityDependencies = Map.of();
    private Map<String, List<Atom>> closureSeedAtoms = Map.of();
    private Path directory;
    private boolean equalityVariant;

    private PlanSet(String namespace, Map<String, Relation> relations, List<Group> groups, List<String> recorded,
                    List<String> recordedForPlans, List<String> recordedForPlansLazyGuarded, Map<String, Path> planFiles,
                    Map<String, List<GuardPattern>> guardPatterns, Set<String> unsatisfiable,
                    Set<String> conditionOnLineage, String rulesDigest, boolean fullLineage, List<Triple> background) {
        this.namespace = namespace;
        this.relations = relations;
        this.groups = groups;
        this.recorded = recorded;
        this.recordedForPlans = recordedForPlans;
        this.recordedForPlansLazyGuarded = recordedForPlansLazyGuarded;
        this.planFiles = planFiles;
        this.guardPatterns = guardPatterns;
        this.unsatisfiable = unsatisfiable;
        this.conditionOnLineage = conditionOnLineage;
        this.rulesDigest = rulesDigest;
        this.fullLineage = fullLineage;
        this.background = List.copyOf(background);
    }

    /** Read {@code plans.json} and the queries next to it. */
    public static PlanSet read(Path dir) {
        return read(dir, false);
    }

    private static PlanSet read(Path dir, boolean variant) {
        String rulesDigest = PlanBundle.verify(dir);
        if (variant) rulesDigest = PlanBundle.rulesDigest(Rule.parseRules(text(dir.resolve("equality-rules.jena"))));
        JsonObject o = JSON.parseAny(text(dir.resolve(variant ? "equality-plans.json" : "plans.json"))).getAsObject();
        String ns = o.get("namespace").getAsString().value();
        Map<String, Relation> rels = new LinkedHashMap<>();
        Map<String, Path> planFiles = new LinkedHashMap<>();
        Map<String, List<GuardPattern>> guardPatterns = new LinkedHashMap<>();
        Set<String> unsatisfiable = new LinkedHashSet<>();
        Set<String> conditionOnLineage = new LinkedHashSet<>();
        Map<String, List<String>> equalityDependencies = new LinkedHashMap<>();
        Map<String, List<Atom>> closureSeedAtoms = new LinkedHashMap<>();
        JsonObject rs = o.get("relations").getAsObject();
        for (String name : rs.keys()) {
            JsonObject r = rs.get(name).getAsObject();
            if (r.hasKey("equality_dependencies")) equalityDependencies.put(name, strings(r.get("equality_dependencies").getAsArray()));
            if (r.hasKey("closure_seed_atoms")) {
                List<Atom> seeds = new ArrayList<>();
                for (JsonValue value : r.get("closure_seed_atoms").getAsArray()) {
                    JsonArray atom = value.getAsArray();
                    seeds.add(new Atom(atom.get(0).getAsString().value(), strings(atom.get(1).getAsArray())));
                }
                closureSeedAtoms.put(name, List.copyOf(seeds));
            }
            if (r.hasKey("unsatisfiable") && r.get("unsatisfiable").getAsBoolean().value()) {
                unsatisfiable.add(name);
            }
            if (r.hasKey("condition_on_lineage") && r.get("condition_on_lineage").getAsBoolean().value()) {
                conditionOnLineage.add(name);
            }
            if (r.hasKey("plan_file")) {
                planFiles.put(name, dir.resolve(r.get("plan_file").getAsString().value()));
            }
            Kind kind = Kind.valueOf(r.get("plan").getAsString().value().toUpperCase());
            String query = r.hasKey("query") ? text(dir.resolve(r.get("query").getAsString().value())) : null;
            Guard guard = null;
            if (r.hasKey("guard")) {
                JsonObject g = r.get("guard").getAsObject();
                guard = new Guard(g.get("link").getAsString().value(), g.get("direction").getAsString().value().equals("out"),
                        g.get("inv").getAsString().value(), g.get("violators").getAsString().value());
                List<GuardPattern> patterns = new ArrayList<>();
                if (g.hasKey("patterns")) {
                    for (JsonValue pv : g.get("patterns").getAsArray()) {
                        JsonObject pt = pv.getAsObject();
                        patterns.add(new GuardPattern(pt.get("link_u").getAsString().value(),
                                pt.get("direction_u").getAsString().value().equals("out"),
                                pt.get("link_v").getAsString().value(),
                                pt.get("direction_v").getAsString().value().equals("out"),
                                pt.get("inv").getAsString().value()));
                    }
                } else if (!(g.hasKey("kind") && g.get("kind").getAsString().value().equals("nesting"))) {
                    patterns.add(new GuardPattern(guard.link(), guard.outgoing(), guard.link(), guard.outgoing(),
                            guard.inverted()));
                }
                guardPatterns.put(name, List.copyOf(patterns));
            }
            List<Atom> atoms = null;
            if (r.hasKey("atoms")) {
                atoms = new ArrayList<>();
                for (JsonValue a : r.get("atoms").getAsArray()) {
                    JsonArray pair = a.getAsArray();
                    atoms.add(new Atom(pair.get(0).getAsString().value(), strings(pair.get(1).getAsArray())));
                }
            }
            rels.put(name, new Relation(name, NodeFactory.createURI(r.hasKey("iri") ? r.get("iri").getAsString().value() : ns + name), r.get("arity").getAsNumber().value().intValue(),
                    kind, r.get("level").getAsString().value(), r.get("transitive").getAsBoolean().value(),
                    r.get("symmetric").getAsBoolean().value(), query, guard, strings(r.get("touched_groups").getAsArray()),
                    atoms));
        }
        List<Group> groups = new ArrayList<>();
        for (JsonValue v : o.get("groups").getAsArray()) {
            JsonObject g = v.getAsObject();
            List<Integer> idx = new ArrayList<>();
            for (JsonValue i : g.get("bot_rules").getAsArray()) {
                idx.add(i.getAsNumber().value().intValue());
            }
            groups.add(new Group(g.get("id").getAsString().value(), strings(g.get("relations").getAsArray()),
                    g.get("safe").getAsBoolean().value(), idx));
        }
        List<String> record = strings(o.get("record").getAsArray());
        List<String> recordPlans = o.hasKey("record_plans") ? strings(o.get("record_plans").getAsArray()) : record;
        List<String> recordLazy = o.hasKey("record_plans_lazy_guarded")
                ? strings(o.get("record_plans_lazy_guarded").getAsArray()) : null;
        List<Triple> background = List.of();
        if (o.hasKey("background")) {
            String name = o.get("background").getAsString().value();
            if (!name.equals("background.nt") && !name.equals("equality-background.nt")) throw new IllegalArgumentException("Invalid background filename");
            var graph = org.apache.jena.riot.RDFDataMgr.loadGraph(dir.resolve(name).toUri().toString());
            try { background = graph.find().toList(); } finally { graph.close(); }
        }
        PlanSet result = new PlanSet(ns, Collections.unmodifiableMap(rels), groups, record, recordPlans, recordLazy,
                Collections.unmodifiableMap(planFiles), Collections.unmodifiableMap(guardPatterns),
                Collections.unmodifiableSet(unsatisfiable), Collections.unmodifiableSet(conditionOnLineage), rulesDigest,
                o.hasKey("full_lineage") && o.get("full_lineage").getAsBoolean().value(), background);
        result.equalityDependencies = Map.copyOf(equalityDependencies);
        result.closureSeedAtoms = Map.copyOf(closureSeedAtoms);
        result.directory = dir;
        result.equalityVariant = o.hasKey("equality_variant");
        return result;
    }

    public Map<String, List<String>> equalityDependencies() { return equalityDependencies; }
    public List<Atom> closureSeedAtoms(String relation) { return closureSeedAtoms.get(relation); }

    /** The paired alternative bundle generated for ABox equality, with its own matching rules. */
    public PlanSet withAboxEquality() {
        if (fullLineage) return this;
        if (!equalityVariant || directory == null) throw new IllegalArgumentException("The plan bundle has no ABox-equality variant");
        return read(directory, true);
    }

    public List<Rule> equalityRules() {
        return Rule.parseRules(text(directory.resolve("equality-rules.jena")));
    }

    /** Reject rules supplied from a different generation, including a changed rule order. */
    public void requireMatchingRules(List<Rule> rules) {
        if (rulesDigest != null && !rulesDigest.equals(PlanBundle.rulesDigest(rules))) {
            throw new IllegalArgumentException("Rules do not match the generated plan bundle");
        }
    }

    public boolean verifiedBundle() { return rulesDigest != null; }
    public boolean fullLineage() { return fullLineage; }
    public List<Triple> background() { return background; }

    private static List<String> strings(JsonArray a) {
        List<String> out = new ArrayList<>();
        for (JsonValue v : a) {
            out.add(v.getAsString().value());
        }
        return out;
    }

    private static String text(Path p) {
        try {
            return Files.readString(p);
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    public String namespace() {
        return namespace;
    }

    public Map<String, Relation> relations() {
        return relations;
    }

    public List<Group> groups() {
        return groups;
    }

    /** The relations whose rule firings the lineage recorder keeps when the graph is inconsistent. */
    public List<String> recorded() {
        return recorded;
    }

    /**
     * The relations whose rule firings the plans need on their own: the dependencies of the lineage, guarded and
     * closure plans. On a consistent graph conditioning changes nothing, so the recorder keeps only these.
     */
    public List<String> recordedForPlans() {
        return recordedForPlans;
    }

    /**
     * The relations whose rule firings the plans need when guarded relations take the lineage of their violators from
     * the rewriting instead of the recorder: the dependencies of the lineage and closure plans only. Null when the
     * bundle does not list them.
     */
    public List<String> recordedForPlansLazyGuarded() {
        return recordedForPlansLazyGuarded;
    }

    /** The lifted plan file of a safe or guarded relation, or null if the generator wrote none. */
    public Path planFile(String relation) {
        return planFiles.get(relation);
    }

    /** The patterns of the data guard of a guarded relation, or null if it has none. */
    public List<GuardPattern> guardPatterns(String relation) {
        return guardPatterns.get(relation);
    }

    /** Whether the single atom of the relation entails bottom, so that each of its facts has Pr(f | cons) = 0. */
    public boolean unsatisfiable(String relation) {
        return unsatisfiable.contains(relation);
    }

    /**
     * Whether the relation has proofs that entail bottom but touches no group with bottom rules, so that
     * Pr(f | cons) comes from the fact's lineage and is not Pr(f).
     */
    public boolean conditionOnLineage(String relation) {
        return conditionOnLineage.contains(relation);
    }

    /**
     * A copy that records the rule firings of every relation, for callers that need the lineage of every derived
     * triple. The plans of the relations stay as they are.
     */
    public PlanSet recordingAll() {
        List<String> all = List.copyOf(relations.keySet());
        PlanSet copy = new PlanSet(namespace, relations, groups, all, all, all, planFiles, guardPatterns, unsatisfiable,
                conditionOnLineage, rulesDigest, fullLineage, background);
        copy.equalityDependencies = equalityDependencies;
        copy.closureSeedAtoms = closureSeedAtoms;
        copy.directory = directory;
        copy.equalityVariant = equalityVariant;
        return copy;
    }

    /** The relation of a triple: the class of an rdf:type triple, the property otherwise; null if unknown. */
    public Relation relationOf(Triple t) {
        Node p = t.getPredicate();
        Node key = RDF.type.asNode().equals(p) && t.getObject().isURI() ? t.getObject() : p;
        if (!key.isURI()) {
            return null;
        }
        String name = org.probmat.planner.RuleModel.relationName(namespace, key.getURI());
        Relation r = key == p ? null : relations.get(name + org.probmat.planner.RuleModel.CLASS_PUN);
        if (r == null) r = relations.get(name);
        if (r == null && fullLineage && !name.equals("_bot") && !key.getURI().startsWith("urn:probmat:internal:")) {
            return new Relation(name, key, RDF.type.asNode().equals(p) ? 1 : 2, Kind.LINEAGE, "unclassified", false, false,
                    null, null, groups.stream().map(Group::id).toList(), null);
        }
        return r != null && r.covers(t) ? r : null;
    }
}
