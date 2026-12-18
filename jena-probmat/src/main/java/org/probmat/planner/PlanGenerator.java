package org.probmat.planner;

import static org.probmat.planner.RuleModel.*;
import static org.probmat.planner.QueryRewriter.*;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.query.QueryFactory;
import org.probmat.io.PlanBundle;

/** Generates rules and probability plans from one required Turtle TBox. */
public final class PlanGenerator {
    private PlanGenerator() {}

    public static void main(String[] args) throws IOException {
        if (args.length != 2 && (args.length != 4 || !args[2].equals("--imports"))) throw new IllegalArgumentException("Usage: PlanGenerator <tbox.ttl> <new-output-directory> [--imports catalog.json]");
        Map<String, Path> catalog = new LinkedHashMap<>();
        if (args.length == 4) {
            Path file = Path.of(args[3]).toAbsolutePath();
            var entries = org.apache.jena.atlas.json.JSON.parseAny(Files.readString(file)).getAsObject();
            for (String iri : entries.keys()) catalog.put(iri, file.getParent().resolve(entries.get(iri).getAsString().value()));
        }
        generate(Path.of(args[0]), Path.of(args[1]), catalog);
    }

    public static void generate(Path tbox, Path output) throws IOException {
        generate(tbox, output, Map.of());
    }

    public static void generate(Path tbox, Path output, Map<String, Path> catalog) throws IOException {
        if (!Files.isRegularFile(tbox)) throw new IllegalArgumentException("TBox is required: " + tbox);
        OntologySources.Snapshot snapshot = OntologySources.read(tbox, catalog);
        byte[] source = snapshot.compiled();
        Ontology ontology = TBoxCompiler.read(tbox, source);
        if (Files.exists(output)) {
            if (!Files.isDirectory(output)) throw new IllegalArgumentException("Output is not a directory: " + output);
            try (var contents = Files.list(output)) {
                if (contents.findAny().isPresent()) throw new IllegalArgumentException("Output directory must be empty: " + output);
            }
        }
        Map<String, String> files = compile(ontology, tbox.getParent() == null ? "ontology" : tbox.getParent().getFileName().toString());
        files.put("rules.json", json(ontology.rules().stream().map(RuleSpec::json).toList()));
        files.put("rules.jena", ontology.jenaText());
        if (!ontology.fullLineage()) {
            Ontology equality = TBoxCompiler.read(tbox, source, true);
            Map<String, String> variant = compile(equality, "equality");
            variant.put("rules.jena", equality.jenaText());
            variant.put("background.nt", background(equality));
            var variantPlans = org.apache.jena.atlas.json.JSON.parseAny(variant.get("plans.json")).getAsObject();
            variantPlans.put("background", "equality-background.nt");
            var entries = variantPlans.get("relations").getAsObject();
            for (String relation : entries.keys()) {
                var info = entries.get(relation).getAsObject();
                for (String field : List.of("query", "plan_file")) if (info.hasKey(field)) info.put(field, "equality-" + info.get(field).getAsString().value());
            }
            variant.put("plans.json", org.apache.jena.atlas.json.JSON.toString(variantPlans));
            variant.forEach((name, text) -> files.put("equality-" + name, text));
            var primary = org.apache.jena.atlas.json.JSON.parseAny(files.get("plans.json")).getAsObject();
            primary.put("equality_variant", "equality-plans.json");
            files.put("plans.json", org.apache.jena.atlas.json.JSON.toString(primary));
        }
        if (ontology.fullLineage()) files.put("background.nt", ontology.background().stream()
                .map(t -> org.apache.jena.riot.out.NodeFmtLib.strNT(t.getSubject()) + " "
                        + org.apache.jena.riot.out.NodeFmtLib.strNT(t.getPredicate()) + " "
                        + org.apache.jena.riot.out.NodeFmtLib.strNT(t.getObject()) + " .\n")
                .sorted().collect(java.util.stream.Collectors.joining()));
        Map<String, String> hashes = new java.util.TreeMap<>();
        files.forEach((name, text) -> hashes.put(name, sha256(text.getBytes(StandardCharsets.UTF_8))));
        snapshot.documents().forEach((name, data) -> hashes.put(name, sha256(data)));
        hashes.put("tbox.ttl", sha256(source));
        files.put("source.json", json(object("tbox", "tbox.ttl", "sha256", sha256(source),
                "generator", "org.probmat.planner.PlanGenerator", "bundle_version", 1,
                "files_sha256", hashes, "rules_digest", PlanBundle.rulesDigest(ontology.jenaRules()), "inputs", snapshot.inputs())));
        Files.createDirectories(output);
        for (Map.Entry<String, String> file : files.entrySet()) Files.writeString(output.resolve(file.getKey()), file.getValue(), StandardCharsets.UTF_8);
        Files.write(output.resolve("tbox.ttl"), source);
        for (var input : snapshot.documents().entrySet()) Files.write(output.resolve(input.getKey()), input.getValue());
    }

    /** A head r(x, x) only derives loops. Like a head with a constant, the parameterized rewriting of r(a, c) cannot use it. */
    private static boolean loopHead(RuleSpec rule) {
        return rule.head().terms().stream().distinct().count() < rule.head().terms().size();
    }

    private static String background(Ontology ontology) {
        return ontology.background().stream().map(t -> org.apache.jena.riot.out.NodeFmtLib.strNT(t.getSubject()) + " "
                + org.apache.jena.riot.out.NodeFmtLib.strNT(t.getPredicate()) + " "
                + org.apache.jena.riot.out.NodeFmtLib.strNT(t.getObject()) + " .\n").sorted().collect(java.util.stream.Collectors.joining());
    }

    static Map<String, String> compile(Ontology ontology, String family) {
        if (ontology.fullLineage()) return compileRecorded(ontology, family);
        QueryRewriter rewriter = new QueryRewriter(ontology.rules());
        Map<String, String> files = new LinkedHashMap<>();
        Map<String, Map<String, Object>> relations = new LinkedHashMap<>();
        Map<String, Rewriting> rewritings = new HashMap<>();
        Set<String> constantHeads = new HashSet<>();
        for (RuleSpec r : ontology.rules()) {
            if (java.util.stream.Stream.concat(r.body().stream(), java.util.stream.Stream.of(r.head())).anyMatch(a -> a.terms().stream().anyMatch(t -> t.startsWith("#")))) constantHeads.add(r.head().relation());
            if (loopHead(r) || r.body().stream().anyMatch(a -> a.relation().startsWith("@"))) constantHeads.add(r.head().relation());
        }
        Set<String> constantDependent = new HashSet<>();
        Set<String> usedStems = new HashSet<>();
        int fileIndex = 0;
        for (Map.Entry<String, Integer> entry : ontology.arities().entrySet()) {
            String relation = entry.getKey();
            int arity = entry.getValue();
            Rewriting rewriting = rewriter.unfold(relation, arity);
            rewritings.put(relation, rewriting);
            String level = rewriter.level(relation, rewriting);
            boolean transitive = ontology.rules().stream().anyMatch(r -> transitive(r, relation));
            boolean symmetric = ontology.rules().stream().anyMatch(r -> symmetric(r, relation));
            String kind = switch (level) {
                case "L0", "L1-safe" -> "safe";
                case "L1-inversion" -> "guarded";
                case "L1-nonhier" -> "nested";
                case "L2" -> transitive ? "closure" : "lineage";
                default -> "lineage";
            };
            Map<String, Object> info = object("arity", arity, "iri", iri(ontology.namespace(), relation), "plan",
                    kind.equals("nested") ? "guarded" : kind, "level", level, "transitive", transitive, "symmetric", symmetric);
            if (level.equals("L1-undetermined")) info.put("fallback", "unfolding reached a work limit; using lineage");
            if (intersects(rewriter.reach(relation), constantHeads)) {
                constantDependent.add(relation);
                if (!kind.equals("closure")) {
                    kind = "lineage"; info.put("plan", kind); info.put("fallback", "the relation depends on a rule with constants, a datatype test or a loop head; using lineage");
                }
            }
            String stem = relation;
            if (!stem.matches("[A-Za-z][A-Za-z0-9_-]*") || stem.matches("(?i)CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9]")
                    || !usedStems.add(stem.toLowerCase(java.util.Locale.ROOT))) {
                stem = "_relation_" + ++fileIndex;
            }
            if (kind.equals("safe") || kind.equals("guarded") || kind.equals("nested")) {
                try {
                    compileLifted(ontology.namespace(), rewriting.queries(), kind, arity, stem, info, files);
                } catch (LiftedCompiler.Unsupported | Limit ex) {
                    info.put("plan", "lineage");
                    info.put("fallback", (kind.equals("nested") ? "nested guarded" : kind) + " plan not compiled: " + ex.getMessage());
                }
            }
            relations.put(relation, info);
        }
        BottomAnalysis.Result bottom = BottomAnalysis.analyze(ontology, rewriter, rewritings);
        for (var entry : relations.entrySet()) {
            String relation = entry.getKey();
            Map<String, Object> info = entry.getValue();
            Rewriting rewriting = rewritings.get(relation);
            Set<String> symbols = new HashSet<>();
            int throughBottom = 0;
            if (!constantDependent.contains(relation) && rewriting.status().equals("bounded")) {
                for (Set<Atom> query : rewriting.queries()) {
                    if (bottom.chaseAvailable() && rewriter.entailsBottom(query)) throughBottom++;
                    else symbols.addAll(symbols(query));
                }
                if (throughBottom > 0) info.put("bottom_cqs", throughBottom);
            } else {
                symbols.addAll(rewriter.reach(relation));
                throughBottom = (int)symbols.stream().filter(r -> !r.equals(relation) && bottom.killed().contains(r)).count();
            }
            List<String> touched = new ArrayList<>();
            for (Map<String, Object> group : bottom.groups()) {
                if (intersects(symbols, (java.util.Collection<?>)group.get("relations"))) touched.add((String)group.get("id"));
            }
            info.put("touched_groups", touched);
            if (bottom.killed().contains(relation)) info.put("unsatisfiable", true);
            else if (throughBottom > 0) info.put("condition_on_lineage", true);
        }
        Set<String> recordPlans = new java.util.TreeSet<>(), recordLazy = new java.util.TreeSet<>(), record = new java.util.TreeSet<>();
        relations.forEach((r, info) -> {
            String kind = (String)info.get("plan");
            if (!kind.equals("safe")) recordPlans.addAll(rewriter.reach(r));
            if (kind.equals("lineage") || kind.equals("closure")) recordLazy.addAll(rewriter.reach(r));
            if (!((List<?>)info.get("touched_groups")).isEmpty() || info.containsKey("condition_on_lineage")) record.addAll(rewriter.reach(r));
        });
        record.addAll(recordPlans);
        for (int i : bottom.rules()) for (Atom atom : ontology.rules().get(i).body()) {
            if (!atom.relation().startsWith("@")) record.addAll(rewriter.reach(atom.relation()));
        }
        Map<String, Object> plans = object("family", family, "namespace", ontology.namespace(), "relations", relations,
                "groups", bottom.groups(), "bot_rules", bottom.rules(), "record", record, "record_plans", recordPlans,
                "record_plans_lazy_guarded", recordLazy, "record_bottom", !bottom.rules().isEmpty());
        if (bottom.note() != null) plans.put("bottom_groups", "coarse: " + bottom.note());
        files.put("plans.json", json(plans));
        return files;
    }

    private static Map<String, String> compileRecorded(Ontology ontology, String family) {
        Map<String, Object> relations = new LinkedHashMap<>();
        Map<String, String> files = new LinkedHashMap<>();
        List<RuleSpec> ordinary = ontology.rules().stream().filter(r -> !r.head().relation().startsWith("@")
                && !r.head().relation().equals(SAME) && !r.head().relation().equals(DIFFERENT)).toList();
        QueryRewriter dependencies = new QueryRewriter(ordinary);
        Set<String> unsupported = new HashSet<>();
        for (RuleSpec rule : ordinary) if (loopHead(rule) || java.util.stream.Stream.concat(rule.body().stream(), java.util.stream.Stream.of(rule.head()))
                .anyMatch(a -> a.relation().startsWith("@") || a.terms().stream().anyMatch(t -> t.startsWith("#")))) unsupported.add(rule.head().relation());
        QueryRewriter rewriter = new QueryRewriter(ordinary.stream().filter(r -> !unsupported.contains(r.head().relation())).toList());
        List<Integer> bottom = new ArrayList<>();
        for (int i = 0; i < ontology.rules().size(); i++) if (ontology.rules().get(i).head().relation().equals(BOT)) bottom.add(i);
        List<String> touched = bottom.isEmpty() ? List.of() : List.of("G1");
        int index = 0;
        for (var entry : ontology.arities().entrySet()) {
            String r = entry.getKey();
            int arity = entry.getValue();
            boolean transitive = ordinary.stream().anyMatch(rule -> transitive(rule, r));
            boolean symmetric = ordinary.stream().anyMatch(rule -> symmetric(rule, r));
            var info = object("arity", arity, "iri", iri(ontology.namespace(), r), "plan", "lineage", "level", "unclassified",
                    "transitive", transitive, "symmetric", symmetric, "touched_groups", touched);
            Set<String> reach = dependencies.reach(r);
            if (r.startsWith(OWL_NS) || r.startsWith("urn:probmat:internal:") || intersects(reach, unsupported)) {
                info.put("fallback", "the rewriting uses equality, constants or datatype tests not supported by lifted compilation");
            } else {
                Rewriting rewriting = rewriter.unfold(r, arity);
                String level = rewriter.level(r, rewriting);
                info.put("level", level);
                if (level.equals("L0") || level.equals("L1-safe") || level.equals("L1-inversion")) {
                    try {
                        compileLifted(ontology.namespace(), rewriting.queries(), level.equals("L1-inversion") ? "guarded" : "safe",
                                arity, "relation_" + ++index, info, files);
                        info.put("plan", "guarded");
                        info.put("equality_dependencies", reach.stream().filter(s -> !s.startsWith("@")).sorted().toList());
                        info.put("guard_kind", level.equals("L1-inversion") ? "inversion_and_equality" : "equality");
                    } catch (LiftedCompiler.Unsupported | Limit ex) {
                        info.put("fallback", "lifted compilation failed: " + ex.getMessage());
                    }
                } else if (transitive) {
                    info.put("plan", "closure");
                    info.put("equality_dependencies", reach.stream().sorted().toList());
                    QueryRewriter edges = new QueryRewriter(ordinary.stream().filter(rule -> !rule.head().relation().equals(r)
                            || rule.body().stream().noneMatch(a -> a.relation().equals(r))).toList());
                    Rewriting seeds = edges.unfold(r, arity);
                    boolean pureClosure = ordinary.stream().filter(rule -> rule.head().relation().equals(r)
                            && rule.body().stream().anyMatch(a -> a.relation().equals(r)))
                            .allMatch(rule -> transitive(rule, r) || symmetric(rule, r));
                    if (pureClosure && seeds.status().equals("bounded") && seeds.queries().stream().allMatch(q -> q.size() == 1
                            && q.iterator().next().terms().size() == 2
                            && new HashSet<>(q.iterator().next().terms()).equals(Set.of("#a", "#c")))) {
                        info.put("closure_seed_atoms", seeds.queries().stream().flatMap(Set::stream).sorted().map(Atom::json).toList());
                    }
                } else info.put("fallback", "the full rewriting is recursive, non-hierarchical or exceeds a work limit");
            }
            relations.put(r, info);
        }
        List<String> all = List.copyOf(relations.keySet());
        List<?> groups = bottom.isEmpty() ? List.of() : List.of(object("id", "G1", "relations", all, "safe", false, "bot_rules", bottom));
        Map<String, Object> plans = object("family", family, "namespace", ontology.namespace(), "relations", relations,
                "groups", groups, "bot_rules", bottom, "record", all, "record_plans", all, "record_plans_lazy_guarded", all,
                "record_bottom", !bottom.isEmpty(), "full_lineage", true, "background", "background.nt",
                "bottom_groups", "coarse: equality can connect relations at runtime");
        files.put("plans.json", json(plans));
        return files;
    }

    private static boolean transitive(RuleSpec r, String relation) {
        if (!r.head().relation().equals(relation) || r.head().terms().size() != 2 || r.body().size() != 2
                || r.body().stream().anyMatch(a -> !a.relation().equals(relation))) return false;
        Atom a = r.body().get(0), b = r.body().get(1);
        return chain(a, b, r.head()) || chain(b, a, r.head());
    }
    private static boolean chain(Atom a, Atom b, Atom head) {
        return a.terms().get(1).equals(b.terms().get(0)) && head.terms().equals(List.of(a.terms().get(0), b.terms().get(1)));
    }
    private static boolean symmetric(RuleSpec r, String relation) {
        return r.head().relation().equals(relation) && r.head().terms().size() == 2 && r.body().size() == 1
                && r.body().get(0).relation().equals(relation) && r.head().terms().equals(List.of(r.body().get(0).terms().get(1), r.body().get(0).terms().get(0)));
    }

    /**
     * Compiles a safe, guarded (inversion) or nested (nesting) relation. A nested relation gets the guarded plan whose
     * projections may leave atoms without their variable and the data guard of {@link CollisionGuards}; when that
     * guard is empty, no data can make the plan inexact and the relation is safe.
     */
    private static void compileLifted(String namespace, List<Set<Atom>> queries, String kind, int arity, String stem,
                                      Map<String, Object> info, Map<String, String> files) {
        boolean nested = kind.equals("nested");
        boolean guarded = kind.equals("guarded") || nested;
        LiftedCompiler compiler = new LiftedCompiler(guarded, nested);
        LiftedCompiler.Node plan = compiler.compile(queries, arity == 1 ? List.of("#a") : List.of("#a", "#c"));
        List<Set<Atom>> equalQueries = null;
        LiftedCompiler.Node equalPlan = null;
        Set<String> inverted = new java.util.TreeSet<>(compiler.inverted);
        if (arity == 2) {
            equalQueries = minimize(queries.stream().map(c -> map(c, t -> t.equals("#c") ? "#a" : t)).toList(), false, new Budget(2_000_000));
            LiftedCompiler equalCompiler = new LiftedCompiler(guarded, nested);
            equalPlan = equalCompiler.compile(equalQueries, List.of("#a"));
            inverted.addAll(equalCompiler.inverted);
        }
        SparqlRenderer renderer = new SparqlRenderer(namespace);
        String query = renderer.query(queries, plan, arity, equalQueries, equalPlan);
        QueryFactory.create(query);
        Map<String, Object> guard = null;
        if (nested) {
            List<LiftedCompiler.Node> plans = equalPlan == null ? List.of(plan) : List.of(plan, equalPlan);
            List<List<String>> scopes = equalPlan == null ? List.of(List.of("#a")) : List.of(List.of("#a", "#c"), List.of("#a"));
            String violators = CollisionGuards.query(renderer, plans, scopes);
            if (violators == null) {
                info.put("plan", "safe");
            } else {
                guard = object("kind", "nesting", "link", "", "direction", "out", "inv", String.join(",", inverted),
                        "violators", violators);
                info.put("guard_kind", "nesting");
            }
        } else if (kind.equals("guarded")) {
            guard = guard(renderer, queries, inverted);
        }
        Map<String, Object> tree = object("plan", plan.json(), "plan_eq", equalPlan == null ? null : equalPlan.json(),
                "ucq", queriesJson(queries), "ucq_eq", equalQueries == null ? null : queriesJson(equalQueries));
        files.put(stem + ".plan.json", json(tree)); files.put(stem + ".rq", query);
        info.put("plan_file", stem + ".plan.json"); info.put("query", stem + ".rq");
        if (guard != null) info.put("guard", guard);
        if (kind.equals("safe") && queries.stream().allMatch(c -> c.size() == 1)) info.put("atoms", queries.stream().flatMap(Set::stream).sorted().map(Atom::json).toList());
    }

    private record Link(String relation, boolean outgoing) implements Comparable<Link> {
        public int compareTo(Link other) { int c = relation.compareTo(other.relation); return c != 0 ? c : Boolean.compare(outgoing, other.outgoing); }
        String direction() { return outgoing ? "out" : "in"; }
        String pattern(SparqlRenderer renderer, String variable) {
            return outgoing ? "?a " + renderer.iri(relation) + " " + variable : variable + " " + renderer.iri(relation) + " ?a";
        }
    }
    private static Map<String, Object> guard(SparqlRenderer renderer, List<Set<Atom>> queries, Set<String> inverted) {
        Set<Link> links = new java.util.TreeSet<>();
        for (Set<Atom> query : queries) for (Atom atom : query) {
            if (!inverted.contains(atom.relation()) || !atom.terms().stream().allMatch(RuleModel::variable)) continue;
            for (Atom other : query) if (other.terms().contains("#a") && intersects(other.terms(), atom.terms())) {
                links.add(new Link(other.relation(), other.terms().get(0).equals("#a")));
            }
        }
        if (links.isEmpty() || inverted.isEmpty()) throw new LiftedCompiler.Unsupported("no guard links for the inversion");
        List<Map<String, Object>> patterns = new ArrayList<>();
        List<String> branches = new ArrayList<>();
        for (Link a : links) for (Link b : links) for (String inv : inverted) {
            patterns.add(object("link_u", a.relation, "direction_u", a.direction(), "link_v", b.relation, "direction_v", b.direction(), "inv", inv));
            branches.add("{ " + a.pattern(renderer, "?u") + " . " + b.pattern(renderer, "?v") + " . ?u " + renderer.iri(inv)
                    + " ?v FILTER(!sameTerm(?u, ?v)) BIND(?u AS ?fs) BIND(" + renderer.iri(inv) + " AS ?fp) BIND(?v AS ?fo) }");
        }
        String query = SparqlRenderer.PREFIXES + "SELECT DISTINCT ?a ?fs ?fp ?fo WHERE { " + String.join(" UNION ", branches) + " }\n";
        QueryFactory.create(query);
        return object("link", String.join(",", links.stream().map(Link::relation).toList()), "direction", links.iterator().next().direction(),
                "inv", String.join(",", inverted), "patterns", patterns, "violators", query);
    }
    private static String sha256(byte[] bytes) {
        try { return java.util.HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes)); }
        catch (NoSuchAlgorithmException ex) { throw new IllegalStateException(ex); }
    }
}
