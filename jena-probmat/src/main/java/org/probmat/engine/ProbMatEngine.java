package org.probmat.engine;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.BasicForwardRuleInfGraph;
import org.apache.jena.reasoner.rulesys.Rule;
import org.probmat.closure.ClosureLineage;
import org.probmat.closure.TransitiveMaterializer;
import org.probmat.io.AnnotatedGraph;
import org.probmat.lineage.LineageDag;
import org.probmat.lineage.LineageDnf;
import org.probmat.lineage.LineageRecorder;
import org.probmat.lineage.LineageScope;
import org.probmat.plan.BatchedNestedGuard;
import org.probmat.plan.Guards;
import org.probmat.plan.IndexGuards;
import org.probmat.plan.LiftedPlans;
import org.probmat.plan.PlanSet;
import org.probmat.plan.PlanSet.Kind;
import org.probmat.plan.PlanSet.Relation;
import org.probmat.plan.RewritingLineage;
import org.probmat.plan.SafePlans;
import org.probmat.prob.Dnf;
import org.probmat.prob.DnfEstimator;
import org.probmat.prob.Estimate;
import org.probmat.prob.ExactDnf;
import org.probmat.prob.ExternalCounter;
import org.probmat.prob.NotComputed;
import org.probmat.prob.ReadOnce;

/**
 * One run of ProbMat on an annotated graph: materialization with the lineage recorder, then the probability of every
 * fact by the plan of its relation.
 * <ul>
 * <li>safe: the aggregation of the plan over the annotations;</li>
 * <li>guarded: the same for individuals that satisfy the data guard, the lineage for the others;</li>
 * <li>lineage: the recorded lineage, read-once in linear time, otherwise exactly.</li>
 * </ul>
 * Three switches are read when an engine is built.
 * -Dprobmat.planEval: direct (default) evaluates lifted plans in Java ({@link LiftedPlans}); sparql runs the SPARQL
 * query of each plan in ARQ.
 * -Dprobmat.guardEval: index (default) uses {@link IndexGuards} where available, batches supported nested guards and
 * uses SPARQL for the rest; auto skips the indexes; sparql forces ARQ for all guards.
 * -Dprobmat.guardedLineage: rewriting (default) takes the guarded relations out of the recording scope and computes
 * the lineage of a guarded fact, which only the violators of the guard and the conditioning need, from the rewriting
 * ({@link RewritingLineage}); recorded takes it from the recorded derivations. Both defaults need the lifted plan
 * files that {@link org.probmat.planner.PlanGenerator} writes; without them the engine uses sparql and recorded.
 * <p>
 * Conditioning on consistency goes by the components of bottom ({@link ConflictComponents}).
 * -Dprobmat.condBudget, also read when an engine is built, is the budget of its expansions; beyond it
 * {@link #conditionalProbability(Triple)} reports the fact as not computed and {@link #conditionalEstimate} gives
 * sound bounds, and likewise {@link #consistency()} and {@link #consistencyEstimate()} for Pr(cons).
 * <p>
 * A fact R(e, C) of a reach relation ({@link ReachRelations}), such as a class membership reached by a type edge and
 * subclass edges, takes the reach route: the reliability from a new source with an arc to every c of a fact P(e, c)
 * of a first-edge relation P to C in the graph of the closure edges of the transitive relation, when these events
 * are independent (see {@link #reachProbability}); otherwise, or beyond the limits of the cores, its lineage.
 * -Dprobmat.reach=off switches the route off.
 */
public final class ProbMatEngine {
    /** The triple that stands for bottom, as in the rule exporter. */
    public static Node bottomNode(PlanSet plans) {
        return NodeFactory.createURI(plans.namespace() + "_bot");
    }

    /** The default largest number of DNF terms of a lineage. */
    static final int DEFAULT_CAP = 1 << 16;

    /**
     * The largest number of DNF terms of a lineage, {@code -Dprobmat.lineageCap} (default {@link #DEFAULT_CAP}), read
     * when an engine is built.
     */
    private final int cap = Integer.getInteger("probmat.lineageCap", DEFAULT_CAP);

    private final PlanSet plans;
    private final List<Rule> rules;
    private ProbMatEngine queryLineage;
    private NotComputed replayLimit;
    private final boolean lineageOnly;
    private final AnnotatedGraph abox;
    private final LineageRecorder recorder;
    private final LineageScope recordingScope;
    private final Set<String> safeLineage;
    private final Set<String> skipReadOnce;
    private final BasicForwardRuleInfGraph inf;
    private final org.apache.jena.graph.Graph materialized;
    private final Map<String, Double> closureProfile;
    private final boolean fullScope;
    private final long skippedByClosure;
    private final boolean closureFilterOff;
    private final boolean recordedClosure;
    private LineageDag dag;
    private LineageDnf fixpoint;
    private Set<String> equalityAffected = Set.of();
    private final AnnotatedGraph seedInput;
    private final Map<String, Double> timings = new LinkedHashMap<>();
    private int closureLineagesNotComputed;
    private final Map<String, Integer> closureLineageFailures = new java.util.TreeMap<>();
    private final Set<Triple> closureLineageFallbacks = java.util.concurrent.ConcurrentHashMap.newKeySet();
    /** Closure pairs of a full-lineage bundle whose independent seed edges cross a core beyond the exact reliability. */
    private final Set<Triple> closureBeyondCores = java.util.concurrent.ConcurrentHashMap.newKeySet();
    /** Those of {@link #closureBeyondCores} whose recorded lineage was not evaluated either (a limit or the deadline). */
    private final Set<Triple> closureBeyondExact = java.util.concurrent.ConcurrentHashMap.newKeySet();
    private ConflictComponents conflicts;
    private final Map<List<String>, Double> groupProbability = new HashMap<>();
    private final Map<Node, ClosureLineage> closures = new HashMap<>();
    private final Map<Rule, Integer> ruleIndex = new IdentityHashMap<>();
    private final Triple bottom;
    private final ClosureProofs closureProofs;
    private final Map<Triple, Dnf> targetLineages = new LinkedHashMap<>();
    private final Map<Triple, String> targetLimits = new LinkedHashMap<>();
    private Map<String, Set<Set<Triple>>> bottomByGroup;
    private final Map<Triple, Double> planValues = new HashMap<>();
    private final Map<String, Set<Node>> violators = new HashMap<>();
    private final Map<String, Double> planSeconds = new HashMap<>();
    private final Map<String, Double> allPlanSeconds = new HashMap<>();
    private final Map<String, LiftedPlans> lifted = new HashMap<>();
    /** The reach relations by name; empty when the route is off or does not apply to this engine. */
    private final Map<String, ReachRelations.Shape> reachShapes;
    /** The arcs of the reach graph of each pair (reach relation, subject), or empty when they are not usable. */
    private final Map<List<Object>, java.util.Optional<ReachArcs>> reachArcs = new java.util.concurrent.ConcurrentHashMap<>();
    /** The facts of reach relations whose probability came from their lineage. */
    private final Set<Triple> reachFallbacks = java.util.concurrent.ConcurrentHashMap.newKeySet();

    /**
     * @param rules the rules in the order of rules.jena, so that the bottom-rule indices of plans.json match
     */
    public ProbMatEngine(PlanSet plans, AnnotatedGraph abox, List<Rule> rules) {
        this(plans, abox, rules, false);
    }

    private ProbMatEngine(PlanSet plans, AnnotatedGraph abox, List<Rule> rules, boolean completeRecording) {
        String execution = System.getProperty("probmat.execution", "plans");
        if (!Set.of("plans", "lineage").contains(execution)) throw new IllegalArgumentException("Unknown execution mode: " + execution);
        this.lineageOnly = completeRecording || execution.equals("lineage");
        plans.requireMatchingRules(rules);
        Node same = NodeFactory.createURI("http://www.w3.org/2002/07/owl#sameAs");
        Node different = NodeFactory.createURI("http://www.w3.org/2002/07/owl#differentFrom");
        if (!plans.fullLineage() && (abox.asserted().contains(Node.ANY, same, Node.ANY)
                || abox.asserted().contains(Node.ANY, different, Node.ANY)
                || abox.asserted().contains(Node.ANY, org.apache.jena.vocabulary.RDF.type.asNode(), NodeFactory.createURI("http://www.w3.org/2002/07/owl#Nothing")))) {
            plans = plans.withAboxEquality();
            rules = plans.equalityRules();
            plans.requireMatchingRules(rules);
        }
        this.plans = plans;
        this.rules = List.copyOf(rules);
        boolean liftedFiles = this.plans.relations().values().stream()
                .filter(r -> r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED)
                .allMatch(r -> this.plans.planFile(r.name()) != null);
        this.planDirect = liftedSwitch("probmat.planEval", "sparql", liftedFiles);
        this.guardedRewriting = liftedSwitch("probmat.guardedLineage", "recorded", liftedFiles);
        this.safeLineage = controls(plans, "probmat.safeLineage", Kind.SAFE);
        this.skipReadOnce = controls(plans, "probmat.skipReadOnce", Kind.LINEAGE);
        if (plans.fullLineage()) abox = abox.withOntology(plans.background());
        this.seedInput = abox;
        if (plans.fullLineage() && !"false".equals(System.getProperty("probmat.certainCore"))) {
            long started = System.nanoTime();
            var core = CertainMaterialization.prepare(abox, rules);
            abox = core.input();
            timings.put("certain_core_s", (System.nanoTime() - started) / 1e9);
            timings.put("certain_core_facts", (double)core.fixedFacts());
        }
        this.abox = abox;
        this.closureProofs = plans.fullLineage() || completeRecording ? new ClosureProofs(rules, abox) : null;
        this.recordedClosure = completeRecording || plans.fullLineage() || closureModuleOff
                || TransitiveMaterializer.requiresRecordedLineage(rules, abox.asserted());
        Node b = bottomNode(plans);
        this.bottom = Triple.create(b, b, b);
        for (int i = 0; i < rules.size(); i++) {
            ruleIndex.put(rules.get(i), i);
        }
        boolean sparqlPlans = plans.relations().values().stream()
                .anyMatch(r -> r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED);
        if (sparqlPlans && !plans.fullLineage() && !abox.unannotated().isEmpty()) {
            throw new IllegalArgumentException(abox.unannotated().size() + " asserted triples have no probability "
                    + "annotation; the SPARQL plans read annotated triples only, so annotate every asserted triple, "
                    + "with 1.0 for a certain one");
        }
        long t0 = System.nanoTime();
        List<String> planScope = guardedRewriting && plans.recordedForPlansLazyGuarded() != null
                ? plans.recordedForPlansLazyGuarded() : plans.recordedForPlans();
        if (lineageOnly) planScope = List.copyOf(plans.relations().keySet());
        planScope = withSafeDependencies(planScope);
        ClosureCoverage cover = new ClosureCoverage(recordedClosure || lineageOnly ? LineageScope.all() : scope(plans, planScope),
                recordedClosure);
        if (closureProofs != null) cover.certain = t -> this.abox.isAsserted(t) && this.abox.isCertain(t);
        if (closureProofs != null) {
            cover.proofs = closureProofs;
            cover.recorder = new LineageRecorder(LineageScope.all(), closureProofs::normalize,
                    closureProofs::normalizeHead, cover.certain, true);
            closureProofs.seed(cover.recorder, abox);
        }
        BasicForwardRuleInfGraph g = cover.materialize(rules, abox.asserted());
        boolean full = recordedClosure || lineageOnly;
        if (!recordedClosure && g.contains(bottom) && !new HashSet<>(planScope).containsAll(plans.recorded())) {
            timings.put("materialize_plan_scope_s", (System.nanoTime() - t0) / 1e9);
            cover = new ClosureCoverage(scope(plans, withSafeDependencies(plans.recorded())), false);
            g = cover.materialize(rules, abox.asserted());
            full = true;
        }
        LineageRecorder rec = cover.recorder;
        this.skippedByClosure = cover.skipped;
        this.closureFilterOff = cover.filterOff;
        this.recorder = rec;
        this.recordingScope = cover.scope;
        this.inf = g;
        this.materialized = cover.last.materialization();
        this.closureProfile = cover.last.profile();
        this.closureProfile.put("recorded_closure_fallback", recordedClosure ? 1.0 : 0.0);
        this.fullScope = full;
        recorder.freeze();
        timings.put("materialize_s", (System.nanoTime() - t0) / 1e9);
        long t1 = System.nanoTime();
        if (!recordedClosure && plans.relations().values().stream().anyMatch(Relation::transitive)) {
            closureLineages();
        }
        if (closureProofs == null) this.fixpoint = LineageDnf.build(recorder, abox::isAsserted, this::closureLineageOrNull,
                this::ofTransitiveProperty, cap);
        timings.put("lineage_s", fixpoint == null ? 0.0 : (System.nanoTime() - t1) / 1e9);
        this.reachShapes = reachOff || lineageOnly || recordedClosure || closureProofs != null || plans.fullLineage()
                ? Map.of() : ReachRelations.analyze(plans, this.rules);
        timings.put("reach_relations", (double) reachShapes.size());
        long t3 = System.nanoTime();
        if (plans.fullLineage() && !lineageOnly) equalityAffected = org.probmat.plan.EqualityGuards.affected(plans, materialized);
        timings.put("equality_guard_failed_relations", (double)equalityAffected.size());
        AnnotatedGraph asserted = this.abox;
        java.util.function.Predicate<Triple> certainFact = t -> asserted.isAsserted(t) && asserted.isCertain(t);
        IndexGuards index = guardEval.equals("index") ? new IndexGuards(plans.namespace(), materialized, certainFact) : null;
        int indexed = 0, batched = 0, sparql = 0;
        for (Relation r : plans.relations().values()) {
            if (r.kind() != Kind.GUARDED || lineageOnly || guardsOff) continue;
            if (r.guard() == null) {
                violators.put(r.name(), Set.of());
            } else if (index != null && !plans.guardPatterns(r.name()).isEmpty()) {
                violators.put(r.name(), index.violators(plans.guardPatterns(r.name())));
                indexed++;
            } else {
                if (!guardEval.equals("sparql")) {
                    var result = BatchedNestedGuard.tryEvaluate(r.guard().violatorsQuery(), materialized, certainFact);
                    if (result.isPresent()) {
                        violators.put(r.name(), result.get());
                        batched++;
                        continue;
                    }
                }
                violators.put(r.name(), Guards.violators(r, materialized, certainFact));
                sparql++;
            }
        }
        timings.put("guards_s", (System.nanoTime() - t3) / 1e9);
        timings.put("guard_index_relations", (double) indexed);
        timings.put("guard_batch_relations", (double) batched);
        timings.put("guard_sparql_relations", (double) sparql);
        long t2 = System.nanoTime();
        int direct = 0;
        double directSeconds = 0;
        double sparqlSeconds = 0;
        double guardedSparqlSeconds = 0;
        int[] liftedRelations = new int[2];
        double[] liftedSeconds = new double[2];
        for (Relation r : plans.relations().values()) {
            if (lineageOnly) continue;
            if (equalityAffected.contains(r.name())) continue;
            if (safeLineage.contains(r.name())) continue;
            if (guardsOff && r.kind() == Kind.GUARDED) continue;   // no guard, no plan: every fact takes the violators' path
            long tr = System.nanoTime();
            if (r.kind() == Kind.SAFE && safeDirect && r.atoms() != null) {
                planValues.putAll(org.probmat.plan.DirectSafePlans.run(r, plans.namespace(), materialized, abox));
                direct++;
                directSeconds += (System.nanoTime() - tr) / 1e9;
            } else if ((r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED) && planDirect) {
                Set<Node> skip = r.kind() == Kind.GUARDED ? violators.get(r.name()) : Set.of();
                planValues.putAll(LiftedPlans.run(r, lifted(r), materialized, abox, skip));
                int k = r.kind() == Kind.SAFE ? 0 : 1;
                liftedRelations[k]++;
                liftedSeconds[k] += (System.nanoTime() - tr) / 1e9;
            } else if (r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED) {
                planValues.putAll(SafePlans.run(r, abox));
                double sec = (System.nanoTime() - tr) / 1e9;
                sparqlSeconds += sec;
                if (r.kind() == Kind.GUARDED) {
                    guardedSparqlSeconds += sec;
                }
                planSeconds.put(r.name(), sec);
            }
            if (r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED) {
                allPlanSeconds.put(r.name(), (System.nanoTime() - tr) / 1e9);
            }
        }
        timings.put("safe_plans_s", (System.nanoTime() - t2) / 1e9);
        timings.put("safe_relations_direct", (double) direct);
        timings.put("safe_direct_s", directSeconds);
        timings.put("safe_sparql_s", sparqlSeconds);
        timings.put("guarded_sparql_s", guardedSparqlSeconds);
        timings.put("safe_relations_lifted", (double) liftedRelations[0]);
        timings.put("safe_lifted_s", liftedSeconds[0]);
        timings.put("guarded_relations_lifted", (double) liftedRelations[1]);
        timings.put("guarded_lifted_s", liftedSeconds[1]);
    }

    /** The lifted plan of a safe or guarded relation, read on first use. */
    private LiftedPlans lifted(Relation r) {
        return lifted.computeIfAbsent(r.name(), n -> {
            java.nio.file.Path file = plans.planFile(n);
            if (file == null) {
                throw new IllegalStateException("plans.json gives no lifted plan file for " + n
                        + "; regenerate the plans with org.probmat.planner.PlanGenerator");
            }
            return LiftedPlans.read(file, plans.namespace());
        });
    }

    /**
     * The lineage of a fact of a safe or guarded relation from the matches of its rewriting over the asserted triples, which
     * is the minimal DNF of its recorded lineage.
     */
    private Set<Set<Triple>> rewritingClauses(Triple f, Relation r) {
        LiftedPlans lp = lifted(r);
        boolean loop = r.arity() == 2 && f.getSubject().equals(f.getObject());
        Node c = r.arity() == 2 && !loop ? f.getObject() : null;
        return RewritingLineage.clauses(loop ? lp.ucqEq() : lp.ucq(), plans.namespace(), f.getSubject(), c,
                abox.asserted(), cap);
    }

    /**
     * Forwards rule firings to the recorder except the single-body firings on a pair that the closure added, whose
     * head projects the pair onto one end or is itself a closure pair: the first or last edge of a path already
     * derives the head, so its lineage absorbs them. If a closure pair later
     * also becomes an edge, the materialization runs again without the filter.
     */
    /**
     * Whether safe relations with a single-atom rewriting are evaluated directly on the annotations instead of
     * through their SPARQL plan; off unless -Dprobmat.safeDirect=true, read when an engine is built.
     */
    private final boolean safeDirect = "true".equals(System.getProperty("probmat.safeDirect"));

    /**
     * Read once per engine. An unknown guard setting evaluates every guard in SPARQL. planDirect and guardedRewriting
     * are set in the constructor: unset, they hold when the plan bundle has the lifted plan file of every safe and
     * guarded relation.
     */
    private final boolean planDirect;
    private final String guardEval = switch (System.getProperty("probmat.guardEval", "index")) {
        case "auto" -> "auto";
        case "index" -> "index";
        default -> "sparql";
    };
    private final boolean guardedRewriting;

    /** A switch that needs the lifted plan files: off for the value off, on for any other value, unset: liftedFiles. */
    private static boolean liftedSwitch(String key, String off, boolean liftedFiles) {
        String value = System.getProperty(key);
        return value == null ? liftedFiles : !off.equals(value);
    }

    /**
     * The expansion steps of the exact conditioning of one part and of the consistency of one component of bottom,
     * beyond which {@link #conditionalEstimate} bounds the conditional probability: -Dprobmat.condBudget, read when an
     * engine is built, by default {@link ExactDnf#DEFAULT_BUDGET}.
     */
    private final long conditioningBudget = Long.getLong("probmat.condBudget", ExactDnf.DEFAULT_BUDGET);

    /** The closure filter is on unless -Dprobmat.closureFilter=false. */
    static final boolean CLOSURE_FILTER = !"false".equals(System.getProperty("probmat.closureFilter"));

    /**
     * The route switches, read when an engine is built; neither changes a value.
     * -Dprobmat.guards=off switches the guard certification off: no guard is evaluated and no plan of a guarded
     * relation runs, so every fact of a guarded relation takes the path of a guard violator (its lineage).
     * -Dprobmat.closureModule=off switches the transitive closure module off: the transitive rules stay in RETE and
     * are recorded like every other rule, and a closure pair gets the probability of its recorded path lineage
     * instead of the two-terminal reliability of {@link ClosureLineage}. The conflict components have their own switch,
     * -Dprobmat.conflictComponents=single ({@link ConflictComponents}).
     */
    private final boolean guardsOff = "off".equals(System.getProperty("probmat.guards"));
    private final boolean closureModuleOff = "off".equals(System.getProperty("probmat.closureModule"));

    /**
     * -Dprobmat.reach=off switches the reach route off: the facts of a reach relation get the probability of their
     * lineage. The route also stays off without the closure module.
     */
    private final boolean reachOff = "off".equals(System.getProperty("probmat.reach"));

    /** The state of the switches that shape this engine, for the records of a run. */
    public Map<String, String> switches() {
        Map<String, String> m = new LinkedHashMap<>();
        m.put("execution", lineageOnly ? "lineage" : "plans");
        m.put("guards", guardsOff ? "off" : "on");
        m.put("closureModule", closureModuleOff ? "off" : "on");
        m.put("reach", reachOff ? "off" : "on");
        m.put("conflictComponents", ConflictComponents.splitByDefault() ? "split" : "single");
        m.put("recordedClosure", Boolean.toString(recordedClosure));
        m.put("planEval", planDirect ? "direct" : "sparql");
        m.put("guardEval", guardEval);
        m.put("guardedLineage", guardedRewriting ? "rewriting" : "recorded");
        m.put("safeDirect", Boolean.toString(safeDirect));
        if (!safeLineage.isEmpty()) m.put("safeLineage", String.join(",", safeLineage));
        if (!skipReadOnce.isEmpty()) m.put("skipReadOnce", String.join(",", skipReadOnce));
        return m;
    }

    static final class ClosureCoverage implements org.probmat.rete.FiringListener {
        final LineageScope scope;
        final boolean recordClosures;
        LineageRecorder recorder;
        TransitiveMaterializer closure;
        TransitiveMaterializer last;
        Set<Node> transitive = Set.of();
        long skipped;
        boolean filterOff;
        java.util.function.Predicate<Triple> certain = t -> false;
        ClosureProofs proofs;

        ClosureCoverage(LineageScope scope, boolean recordClosures) {
            this.scope = scope;
            this.recordClosures = recordClosures;
            this.filterOff = recordClosures;
            this.recorder = new LineageRecorder(scope);
        }

        BasicForwardRuleInfGraph materialize(List<Rule> rules, org.apache.jena.graph.Graph data) {
            TransitiveMaterializer tm = new TransitiveMaterializer(rules, data, this, !recordClosures || proofs != null);
            closure = tm;
            last = tm;
            transitive = new HashSet<>(tm.split().transitive());
            BasicForwardRuleInfGraph g = tm.run();
            if (proofs != null) {
                proofs.finish(recorder, tm.materialization());
                return g;
            }
            if (tm.someClosurePairIsAlsoAnEdge()) {
                filterOff = true;
                skipped = 0;
                closure = null;
                recorder = new LineageRecorder(scope);
                last = new TransitiveMaterializer(rules, data, recorder);
                g = last.run();
            }
            return g;
        }

        @Override
        public boolean observesClass(Node c) {
            return recorder.observesClass(c);
        }

        @Override
        public void onFiring(Rule rule, org.apache.jena.reasoner.rulesys.BindingEnvironment env, Triple head,
                             boolean fresh) {
            if (certain.test(head)) return;
            if (proofs != null && proofs.handlesSymmetry(rule)) return;
            if (proofs == null && closure != null && covered(rule, env, head)) {
                skipped++;
                return;
            }
            recorder.onFiring(rule, env, head, fresh);
        }

        private boolean covered(Rule rule, org.apache.jena.reasoner.rulesys.BindingEnvironment env, Triple head) {
            if (!CLOSURE_FILTER || rule.bodyLength() != 1
                    || !(rule.getBodyElement(0) instanceof org.apache.jena.reasoner.TriplePattern tp)) {
                return false;
            }
            Node p = tp.getPredicate();
            if (!transitive.contains(p)) {
                return false;
            }
            Triple body = env.instantiate(tp);
            if (!closure.closurePairs(p).contains(body)) {
                return false;
            }
            boolean unary = org.apache.jena.vocabulary.RDF.type.asNode().equals(head.getPredicate());
            return unary || closure.closurePairs(p).contains(head);
        }
    }

    /** Firings that the closure filter left out, and whether the filter had to be switched off. */
    public long skippedByClosure() {
        return skippedByClosure;
    }

    public boolean closureFilterOff() {
        return closureFilterOff;
    }

    /** Construction timings in seconds and counts, including relations checked by each guard evaluator. */
    public Map<String, Double> timings() {
        return timings;
    }

    /** Whether the recorder kept the conditioning scope as well, which happens only when bottom is derived. */
    public boolean fullScope() {
        return fullScope;
    }

    /** The recorder of the materialization run, for the controls that read the derivations themselves. */
    public LineageRecorder recorder() {
        return recorder;
    }

    /** The recorded rule firings and the distinct triples in the log. */
    public long[] recordedCounts() {
        return new long[] {recorder.log().firingCount(), recorder.dictionary().size()};
    }

    /** The closure pairs used in recorded derivations whose path lineage exceeded its limit. */
    public int closureLineagesNotComputed() {
        return closureLineagesNotComputed;
    }

    /** Limit that actually prevented each closure DNF, before propagating incompleteness. */
    public Map<String, Integer> closureLineageFailures() {
        return Map.copyOf(closureLineageFailures);
    }

    /** The triples whose fixpoint DNF exceeded a term or intermediate expansion budget. */
    public int lineagesCapped() {
        return fixpoint == null ? 0 : fixpoint.capped();
    }

    /**
     * The edges of every transitive relation with their lineages, for {@link ClosureLineage}. The lineages of the
     * body triples come from a fixpoint without the closure, restricted to what the derivations of the edges depend
     * on; without transitive relations the engine builds no such fixpoint.
     */
    private void closureLineages() {
        List<Relation> transitive = new ArrayList<>();
        Map<Relation, List<Triple>> edgeTriples = new LinkedHashMap<>();
        java.util.stream.IntStream.Builder roots = java.util.stream.IntStream.builder();
        for (Relation r : plans.relations().values()) {
            if (r.transitive()) {
                transitive.add(r);
                List<Triple> ts = inf.find(Node.ANY, r.node(), Node.ANY).toList();
                edgeTriples.put(r, ts);
                for (Triple t : ts) {
                    int id = recorder.dictionary().lookup(t);
                    for (int k = 0; id >= 0 && k < recorder.log().derivationCount(id); k++) {
                        int pos = recorder.log().derivation(id, k);
                        for (int i = 0; i < recorder.log().bodyLengthAt(pos); i++) {
                            roots.add(recorder.log().bodyAt(pos, i));
                        }
                    }
                }
            }
        }
        LineageDnf withoutClosure = LineageDnf.build(recorder, abox::isAsserted, null, t -> false, cap,
                roots.build().toArray());
        for (Relation r : transitive) {
            Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
            for (Triple t : edgeTriples.get(r)) {
                Set<Set<Triple>> l = withoutCertainFacts(edgeLineage(t, r, withoutClosure));
                if (!l.isEmpty()) {
                    edges.put(t, l);
                }
            }
            closures.put(r.node(), new ClosureLineage(r.symmetric(), edges));
        }
    }

    /**
     * The lineage of a triple of the transitive property r as an edge of the closure: the triple itself if it is
     * asserted, and its recorded derivations by rules whose bodies contain no triple of r (subproperties, for
     * example). Derivations from triples of r, such as the symmetry rule, add no edge; a symmetric property is walked
     * in both directions instead. Empty if the triple is only a closure pair.
     */
    /**
     * The edge lineage with the certain asserted facts removed from every clause: a certain fact is true in every
     * world. A clause that becomes empty makes the edge certain, which lets the closure treat paths of certain edges
     * (for example a certain class or part-of hierarchy) as true without enumerating them.
     */
    private Set<Set<Triple>> withoutCertainFacts(Set<Set<Triple>> lineage) {
        Set<Set<Triple>> result = new LinkedHashSet<>();
        for (Set<Triple> clause : lineage) {
            Set<Triple> kept = new LinkedHashSet<>();
            for (Triple t : clause) {
                if (!certainFact(t)) {
                    kept.add(t);
                }
            }
            if (kept.isEmpty()) {
                return Set.of(Set.of());
            }
            result.add(kept.size() == clause.size() ? clause : kept);
        }
        return result;
    }

    private Set<Set<Triple>> edgeLineage(Triple t, Relation r, LineageDnf withoutClosure) {
        List<Set<Triple>> clauses = new ArrayList<>();
        if (abox.isAsserted(t)) {
            clauses.add(Set.of(t));
        }
        int id = recorder.dictionary().lookup(t);
        for (int k = 0; id >= 0 && k < recorder.log().derivationCount(id); k++) {
            int pos = recorder.log().derivation(id, k);
            List<Set<Triple>> acc = List.of(Set.of());
            boolean fromClosure = false;
            for (int i = 0; i < recorder.log().bodyLengthAt(pos); i++) {
                Triple b = recorder.dictionary().triple(recorder.log().bodyAt(pos, i));
                if (r.covers(b)) {
                    fromClosure = true;
                    break;
                }
                if (!withoutClosure.isComplete(b)) {
                    throw new UnsupportedOperationException("the edge " + t + " depends on " + b + ", which has no lineage");
                }
                acc = product(acc, withoutClosure.clauses(b));
            }
            if (!fromClosure) {
                clauses.addAll(acc);
            }
        }
        return minimizeClauses(clauses);
    }

    private static List<Set<Triple>> product(List<Set<Triple>> acc, Set<Set<Triple>> next) {
        new org.probmat.lineage.ClauseBudget().product(acc, next);
        List<Set<Triple>> out = new ArrayList<>();
        for (Set<Triple> a : acc) {
            for (Set<Triple> b : next) {
                Set<Triple> m = new HashSet<>(a);
                m.addAll(b);
                out.add(m);
            }
        }
        return new ArrayList<>(minimizeClauses(out));
    }

    /**
     * The clauses without duplicates and without those that contain another clause, by increasing size, as
     * {@link LineageDnf#minimize} over the triples numbered in order of first occurrence.
     */
    private static Set<Set<Triple>> minimizeClauses(List<Set<Triple>> clauses) {
        Map<Triple, Integer> index = new HashMap<>();
        List<Triple> variables = new ArrayList<>();
        List<java.util.BitSet> terms = new ArrayList<>();
        for (Set<Triple> c : clauses) {
            java.util.BitSet b = new java.util.BitSet();
            for (Triple t : c) {
                b.set(index.computeIfAbsent(t, k -> {
                    variables.add(k);
                    return variables.size() - 1;
                }));
            }
            terms.add(b);
        }
        Set<Set<Triple>> keep = new LinkedHashSet<>();
        for (java.util.BitSet b : LineageDnf.minimize(terms)) {
            Set<Triple> c = new LinkedHashSet<>();
            b.stream().forEach(v -> c.add(variables.get(v)));
            keep.add(c);
        }
        return keep;
    }

    /**
     * The path lineage of a triple of a transitive property, or null for any other triple. Throws
     * {@link NotComputed} when the enumeration of the paths exceeds its limit.
     */
    Set<Set<Triple>> closureLineage(Triple t) {
        Relation r = plans.relationOf(t);
        if (recordedClosure || r == null || !r.transitive()) {
            return null;
        }
        return closures.get(r.node()).lineage(t.getSubject(), t.getObject());
    }

    /** As {@link #closureLineage}, with null for a lineage beyond the limit, which leaves its dependents incomplete. */
    private Set<Set<Triple>> closureLineageOrNull(Triple t) {
        try {
            return closureLineage(t);
        } catch (NotComputed e) {
            closureLineagesNotComputed++;
            closureLineageFailures.merge(e.getMessage(), 1, Integer::sum);
            return null;
        }
    }

    /** Pr of a DNF given as clauses of asserted triples. */
    double probability(Set<Set<Triple>> clauses) {
        return probability(dnf(clauses));
    }

    private static Dnf dnf(Set<Set<Triple>> clauses) {
        List<Triple> vars = new ArrayList<>();
        Map<Triple, Integer> index = new HashMap<>();
        List<BitSet> terms = new ArrayList<>();
        for (Set<Triple> c : clauses) {
            BitSet b = new BitSet();
            for (Triple v : c) {
                b.set(index.computeIfAbsent(v, k -> {
                    vars.add(k);
                    return vars.size() - 1;
                }));
            }
            terms.add(b);
        }
        return Dnf.of(vars, terms);
    }

    /**
     * Pr of a closure pair: the two-terminal reliability of {@link ClosureLineage} when the edges are independent,
     * otherwise the probability of the path lineage.
     */
    public double closureProbability(Triple f) {
        if (!closureLineageFallbacks.contains(f)) {
            try {
                OptionalDouble rel = closureReliability(f);
                if (rel.isPresent()) return rel.getAsDouble();
            } catch (NotComputed ex) {
                if (!plans.fullLineage()) throw ex;
                // Recorded OWL proofs may be much smaller than the seed graph's reliability block.
                closureBeyondCores.add(f);
            }
            closureLineageFallbacks.add(f);
        }
        try {
            return probability(lineageDnf(f));
        } catch (NotComputed | org.probmat.prob.EvaluationDeadline.Expired ex) {
            // Neither route gave the value; estimate(f) then goes to the reliability estimate without this expansion.
            if (closureBeyondCores.contains(f)) closureBeyondExact.add(f);
            throw ex;
        }
    }

    /** The two-terminal reliability of a closure pair, empty when the edges are not independent. */
    public OptionalDouble closureReliability(Triple f) {
        Relation r = relation(f);
        if (!r.transitive()) {
            throw new IllegalArgumentException(f + " is not a closure pair");
        }
        if (closureModuleOff) return OptionalDouble.empty();
        if (recordedClosure) {
            ClosureLineage closure = recordedClosureLineage(r);
            if (closure == null) return OptionalDouble.empty();
            return closure.reliability(f.getSubject(), f.getObject(), this::probability);
        }
        return closures.get(r.node()).reliability(f.getSubject(), f.getObject(), this::probability);
    }

    /**
     * The seed graph of a closure relation under recorded closure, built from the original input on first use; null
     * when the plan gives the relation no seed atoms or an equality affects it, so that its pairs are no reliability
     * problem over these edges.
     */
    private ClosureLineage recordedClosureLineage(Relation r) {
        List<PlanSet.Atom> seeds = plans.closureSeedAtoms(r.name());
        if (seeds == null || equalityAffected.contains(r.name())) return null;
        return closures.computeIfAbsent(r.node(), key -> {
            Map<Triple, Set<Set<Triple>>> edges = new LinkedHashMap<>();
            for (PlanSet.Atom atom : seeds) {
                Node predicate = NodeFactory.createURI(org.probmat.planner.RuleModel.iri(plans.namespace(), atom.relation()));
                var facts = seedInput.asserted().find(Node.ANY, predicate, Node.ANY);
                try {
                    while (facts.hasNext()) {
                        Triple source = facts.next();
                        boolean forward = atom.terms().get(0).equals("#a");
                        Triple edge = Triple.create(forward ? source.getSubject() : source.getObject(), r.node(), forward ? source.getObject() : source.getSubject());
                        edges.computeIfAbsent(edge, k -> new LinkedHashSet<>()).add(certainFact(source) ? Set.of() : Set.of(source));
                    }
                } finally { facts.close(); }
            }
            return new ClosureLineage(r.symmetric(), edges);
        });
    }

    /**
     * The reliability estimate of a closure pair ({@link ClosureLineage#reliabilityEstimate}), under recorded closure
     * over the seed graph of {@link #recordedClosureLineage}; empty when the closure module is off, the relation has no
     * seed graph or the edges are not independent.
     */
    private java.util.Optional<Estimate> closureReliabilityEstimate(Triple f, Relation r) {
        if (closureModuleOff) return java.util.Optional.empty();
        ClosureLineage closure = recordedClosure ? recordedClosureLineage(r) : closures.get(r.node());
        if (closure == null) return java.util.Optional.empty();
        return closure.reliabilityEstimate(f.getSubject(), f.getObject(), this::probability);
    }

    /** The lineage of a triple as clauses of asserted triples. */
    Set<Set<Triple>> clauses(Triple t) {
        Dnf d = lineageDnf(t);
        Set<Set<Triple>> out = new LinkedHashSet<>();
        for (BitSet b : d.terms()) {
            Set<Triple> c = new LinkedHashSet<>();
            b.stream().forEach(i -> c.add(d.variables().get(i)));
            out.add(c);
        }
        return out;
    }

    /**
     * The lineage of bottom split by group: the recorded derivations of bottom by the rules of each group of
     * plans.json, with the lineages of their body triples multiplied out.
     */
    public Map<String, Set<Set<Triple>>> bottomByGroup() {
        if (bottomByGroup != null) {
            return bottomByGroup;
        }
        if (plans.fullLineage()) {
            if (plans.groups().size() != 1) throw new IllegalStateException("Recorded OWL plans require one bottom group");
            bottomByGroup = Map.of(plans.groups().get(0).id(), materialized.contains(bottom) ? clauses(bottom) : Set.of());
            return bottomByGroup;
        }
        Map<Integer, String> groupOfRule = new HashMap<>();
        Map<String, List<Set<Triple>>> acc = new LinkedHashMap<>();
        for (PlanSet.Group g : plans.groups()) {
            acc.put(g.id(), new ArrayList<>());
            for (int i : g.bottomRules()) {
                groupOfRule.put(i, g.id());
            }
        }
        int id = recorder.dictionary().lookup(bottom);
        for (int k = 0; id >= 0 && k < recorder.log().derivationCount(id); k++) {
            int pos = recorder.log().derivation(id, k);
            Integer index = ruleIndex.get(recorder.rule(recorder.log().ruleAt(pos)));
            String g = index == null ? null : groupOfRule.get(index);
            if (g == null) {
                throw new IllegalStateException("a derivation of bottom by a rule outside every group: "
                        + recorder.rule(recorder.log().ruleAt(pos)));
            }
            List<Set<Triple>> prod = List.of(Set.of());
            for (int i = 0; i < recorder.log().bodyLengthAt(pos); i++) {
                prod = product(prod, clauses(recorder.dictionary().triple(recorder.log().bodyAt(pos, i))));
            }
            acc.get(g).addAll(prod);
        }
        Map<String, Set<Set<Triple>>> out = new LinkedHashMap<>();
        acc.forEach((g, l) -> out.put(g, minimizeClauses(l)));
        bottomByGroup = out;
        return out;
    }

    /** The independent components of the lineage of bottom, which condition on consistency; built on first use. */
    public ConflictComponents conflicts() {
        if (conflicts == null) {
            List<Set<Triple>> all = new ArrayList<>();
            bottomByGroup().values().forEach(all::addAll);
            conflicts = new ConflictComponents(all, abox::probability, conditioningBudget);
        }
        return conflicts;
    }

    /**
     * Pr(cons), the product over the components of bottom. It underflows to 0 below about 1e-308, where
     * {@link #consistent} and {@link #log10Consistency} still tell the value.
     */
    public double consistency() {
        return conflicts().consistency();
    }

    /** log10 Pr(cons); -infinity when Pr(cons) = 0. */
    public double log10Consistency() {
        return conflicts().log10Consistency();
    }

    /**
     * Pr(cons) as {@link #consistency()} where every component of bottom stays within the conditioning budget,
     * otherwise sound bounds ({@link ConflictComponents#consistencyEstimate}); exactly 0 when Pr(cons) = 0.
     */
    public Estimate consistencyEstimate() {
        return conflicts().consistencyEstimate();
    }

    /**
     * {lower, upper} of log10 Pr(cons): both {@link #log10Consistency()} where every component of bottom stays within
     * the conditioning budget, otherwise the bounds of {@link #consistencyEstimate()} without underflow; both
     * -infinity when Pr(cons) = 0.
     */
    public double[] log10ConsistencyBounds() {
        return conflicts().log10ConsistencyBounds();
    }

    /** Whether Pr(cons) > 0, decided exactly: no clause of bottom consists of certain triples only. */
    public boolean consistent() {
        return conflicts().consistent();
    }

    /**
     * Pr(f | cons) given the components of bottom that share a triple with the lineage of f; the other components
     * cancel ({@link ConflictComponents}). If the groups of bottom that the relation of f touches have no clause, it is
     * Pr(f), without the lineage of f. Empty when Pr(cons) = 0, where the conditional probability is undefined.
     */
    public OptionalDouble conditionalProbability(Triple f) {
        if (!consistent()) {
            return OptionalDouble.empty();
        }
        Relation r = relation(f);
        if (plans.unsatisfiable(r.name())) {
            return OptionalDouble.of(0.0);
        }
        if (!touches(r)) {
            return OptionalDouble.of(probability(f));
        }
        return OptionalDouble.of(conflicts().conditional(clauses(f), () -> probability(f)));
    }

    /**
     * Pr(f | cons) as {@link #conditionalProbability(Triple)} where the conditioning stays within its budget,
     * otherwise sound bounds ({@link ConflictComponents#conditionalEstimate}); a fact whose relation touches nothing
     * gets {@link #estimate(Triple)}. Empty when Pr(cons) = 0. When the lineage of f is incomplete, the lower bound
     * comes from the terms that the fixpoint keeps, whose conditional probability is at most Pr(f | cons), and the upper
     * bound is 1. Throws {@link NotComputed} when the lineage of bottom is incomplete, because the conflict components
     * need it.
     */
    public java.util.Optional<Estimate> conditionalEstimate(Triple f) {
        if (!consistent()) {
            return java.util.Optional.empty();
        }
        Relation r = relation(f);
        if (plans.unsatisfiable(r.name())) {
            return java.util.Optional.of(Estimate.exact(0.0));
        }
        if (!touches(r)) {
            return java.util.Optional.of(estimate(f));
        }
        Set<Set<Triple>> lineage;
        try {
            lineage = clauses(f);
        } catch (NotComputed incomplete) {
            Set<Set<Triple>> kept = keptClauses(f);
            if (kept.isEmpty()) {
                return java.util.Optional.of(Estimate.bounds(0.0, 1.0));
            }
            Estimate below = conflicts().conditionalEstimate(kept, () -> incompleteEstimate(f));
            return java.util.Optional.of(Estimate.bounds(below.lower(), 1.0));
        }
        return java.util.Optional.of(conflicts().conditionalEstimate(lineage, () -> estimate(f)));
    }

    /** Whether conditioning can change the probabilities of the relation: some group it touches has a clause. */
    private boolean touches(Relation r) {
        boolean touches = false;
        for (String g : r.touchedGroups()) {
            touches |= !bottomByGroup().get(g).isEmpty();
        }
        if (!touches && plans.conditionOnLineage(r.name())) {
            // proofs of f that entail bottom vanish under conditioning; bottom has a lineage only once it is derived
            touches = bottomByGroup().values().stream().anyMatch(c -> !c.isEmpty());
        }
        return touches;
    }

    /**
     * Pr(phi | cons) of a formula given by its lineage over asserted triples, such as a conjunction of facts, by the
     * same components; ifUntouched gives Pr(phi), for a lineage that shares no triple with bottom. Empty when
     * Pr(cons) = 0.
     */
    public OptionalDouble conditionalProbability(java.util.Collection<? extends java.util.Collection<Triple>> lineage,
                                                 java.util.function.DoubleSupplier ifUntouched) {
        if (!consistent()) {
            return OptionalDouble.empty();
        }
        return OptionalDouble.of(conflicts().conditional(lineage, ifUntouched));
    }

    /**
     * The rescaling (Pr(f or Q) - Pr(Q)) / (1 - Pr(Q)), where Q is the part of bottom in the given groups, in plain
     * doubles; with all groups it conditions on the whole of bottom. It loses all precision once 1 - Pr(Q) is below
     * about 1e-16, so it serves only as the reference of the tests on small graphs.
     */
    public OptionalDouble conditionalProbability(Triple f, List<String> groups) {
        if (!consistent()) {
            return OptionalDouble.empty();
        }
        List<Set<Triple>> q = new ArrayList<>();
        for (String g : groups) {
            q.addAll(bottomByGroup().get(g));
        }
        if (q.isEmpty()) {
            return OptionalDouble.of(probability(f));
        }
        Double cached = groupProbability.get(groups);
        double pq = cached != null ? cached : probability(minimizeClauses(q));
        groupProbability.put(List.copyOf(groups), pq);
        List<Set<Triple>> union = new ArrayList<>(q);
        union.addAll(clauses(f));
        double por = probability(minimizeClauses(union));
        return OptionalDouble.of((por - pq) / (1.0 - pq));
    }

    /** All groups of bottom, for conditioning on the whole of bottom. */
    public List<String> allGroups() {
        List<String> out = new ArrayList<>();
        plans.groups().forEach(g -> out.add(g.id()));
        return out;
    }

    /** Whether a triple belongs to a transitive property, whose closure derivations are never recorded. */
    boolean ofTransitiveProperty(Triple t) {
        Relation r = plans.relationOf(t);
        return !recordedClosure && r != null && r.transitive();
    }

    /** The relations of plans.json to record, and bottom. */
    static LineageScope scope(PlanSet plans) {
        return scope(plans, plans.recorded());
    }

    private static Set<String> controls(PlanSet plans, String key, Kind required) {
        String text = System.getProperty(key, "");
        if (text.isEmpty()) return Set.of();
        Set<String> names = new java.util.TreeSet<>(List.of(text.split(",", -1)));
        for (String name : names) {
            Relation relation = plans.relations().get(name);
            if (relation == null || relation.kind() != required)
                throw new IllegalArgumentException(key + " requires a " + required + " relation: " + name);
        }
        return names;
    }

    /** The selected safe heads need their entire dependency cone, including intermediate relations. */
    private List<String> withSafeDependencies(List<String> original) {
        if (safeLineage.isEmpty()) return original;
        Set<String> needed = new java.util.LinkedHashSet<>(safeLineage);
        int before;
        do {
            before = needed.size();
            for (Rule rule : rules) {
                for (var entry : rule.getHead()) {
                    if (!(entry instanceof org.apache.jena.reasoner.TriplePattern head)) continue;
                    Relation r = plans.relationOf(Triple.create(head.getSubject(), head.getPredicate(), head.getObject()));
                    if (r == null || !needed.contains(r.name())) continue;
                    for (var clause : rule.getBody()) {
                        if (!(clause instanceof org.apache.jena.reasoner.TriplePattern t)) continue;
                        Relation body = plans.relationOf(Triple.create(t.getSubject(), t.getPredicate(), t.getObject()));
                        if (body == null) throw new IllegalArgumentException("Unplanned body of " + rule);
                        needed.add(body.name());
                    }
                }
            }
        } while (needed.size() != before);
        needed.addAll(original);
        return List.copyOf(needed);
    }

    static LineageScope scope(PlanSet plans, List<String> names) {
        List<Node> classes = new ArrayList<>();
        List<Node> properties = new ArrayList<>();
        for (String name : names) {
            Relation r = plans.relations().get(name);
            (r.arity() == 1 ? classes : properties).add(r.node());
        }
        properties.add(bottomNode(plans));
        return LineageScope.of(classes, properties);
    }

    /** Every triple of the materialization, asserted triples included. */
    public Set<Triple> materialization() {
        return new HashSet<>(materialized.find().toList());
    }

    /**
     * The materialization as a read-only graph: the RETE graph, and the closure pairs and the rdf:type triples of dead
     * classes that the closure and class hierarchy modules keep out of RETE.
     */
    public org.apache.jena.graph.Graph graph() {
        return materialized;
    }

    /** The RETE graph alone, without the closure pairs and the class triples that the modules keep. */
    public BasicForwardRuleInfGraph reteGraph() {
        return inf;
    }

    /** The phases of the closure module of the final materialization run. */
    public Map<String, Double> closureProfile() {
        return closureProfile;
    }

    /** The lineage DAG of the recorded derivations, built on first use for the cross-checks of the tests. */
    public LineageDag lineage() {
        if (dag == null) {
            dag = LineageDag.build(recorder, abox::isAsserted);
        }
        return dag;
    }

    /** The seconds of the SPARQL plan of each relation that ran one. */
    public Map<String, Double> sparqlPlanSeconds() {
        return planSeconds;
    }

    /** The seconds of the plan of each safe or guarded relation, whichever way it ran (direct, lifted or SPARQL). */
    public Map<String, Double> planSeconds() {
        return allPlanSeconds;
    }

    /** The individuals that violate the data guard of each guarded relation. */
    public Map<String, Set<Node>> guardViolators() {
        return violators;
    }

    /** Whether the fact's individual satisfies the data guard of its guarded relation. */
    public boolean guardHolds(Triple f) {
        if (lineageOnly) throw new IllegalStateException("The lineage control does not evaluate guards");
        Relation r = relation(f);
        if (r.kind() != Kind.GUARDED) {
            throw new IllegalArgumentException(f + " has no guard");
        }
        if (guardsOff) return false;
        return !equalityAffected.contains(r.name()) && !violators.get(r.name()).contains(f.getSubject());
    }

    /** Pr(f) by the plan of the fact's relation. */
    public double probability(Triple f) {
        if (lineageOnly) return lineageProbability(f);
        Relation r = relation(f);
        switch (r.kind()) {
            case SAFE:
                return safeLineage.contains(r.name()) ? lineageProbability(f) : planValue(f, r);
            case GUARDED:
                if (guardHolds(f)) return planValue(f, r);
                if (guardedRewriting && !plans.fullLineage()) {
                    LiftedPlans lp = lifted(r);
                    boolean loop = r.arity() == 2 && f.getSubject().equals(f.getObject());
                    Node c = r.arity() == 2 && !loop ? f.getObject() : null;
                    OptionalDouble factored = org.probmat.plan.FactoredRewriting.evaluate(
                            loop ? lp.ucqEq() : lp.ucq(), plans.namespace(), f.getSubject(), c,
                            abox.asserted(), abox::probability, (long) cap * 16).probability();
                    if (factored.isPresent()) return factored.getAsDouble();
                }
                return lineageProbability(f);
            case LINEAGE:
                ReachRelations.Shape shape = reachShapes.get(r.name());
                return shape == null ? lineageProbability(f) : reachProbability(f, shape);
            case CLOSURE:
                return closureProbability(f);
            default:
                throw new UnsupportedOperationException("plan " + r.kind() + " for " + f);
        }
    }

    /** The relations that take the reach route, by name; empty when the route is off or no relation has the form. */
    public Map<String, ReachRelations.Shape> reachRelations() {
        return reachShapes;
    }

    /**
     * Pr(f) for a fact f = R(e, C) of a reach relation: the probability that a new source s reaches C in the graph
     * whose arcs go from s to every c of a fact P(e, c) of a first-edge relation P, present with the probability of
     * that fact (of the union of their lineages when several P give the same c), and whose other edges are the closure
     * edges of the transitive relation T; if f is asserted, its own probability is one more independent alternative.
     * This is exact when the uncertain asserted triples of the arcs, of the edges and f itself are pairwise disjoint
     * sets, so that all these events are independent. Otherwise, or when an arc
     * has no complete lineage, f gets the probability of its lineage. When the reach graph crosses a core beyond the
     * limits of {@link org.probmat.closure.TwoTerminal}, the lineage is tried as well, and the fact is not computed
     * if that fails too.
     */
    private double reachProbability(Triple f, ReachRelations.Shape shape) {
        if (!reachFallbacks.contains(f)) {
            OptionalDouble value;
            try {
                value = reach(f, shape);
            } catch (NotComputed beyond) {
                double p;
                try {
                    p = lineageProbability(f);
                } catch (NotComputed incomplete) {
                    throw new NotComputed("reach: the reach graph of " + f + " crosses "
                            + beyond.getMessage().replaceFirst("^closure pair crosses ", "")
                            + "; its lineage is not computed either: " + incomplete.getMessage());
                }
                reachFallbacks.add(f);
                return p;
            }
            if (value.isPresent()) {
                return value.getAsDouble();
            }
            reachFallbacks.add(f);
        }
        return lineageProbability(f);
    }

    /** The reach value of f, empty when the events are not independent or an arc has no complete lineage. */
    private OptionalDouble reach(Triple f, ReachRelations.Shape shape) {
        ClosureLineage closure = closures.get(shape.transitive());
        if (closure == null || !closure.independent(this::probability)) {
            return OptionalDouble.empty();
        }
        java.util.Optional<ReachArcs> arcs = reachArcs(f.getSubject(), shape, closure);
        if (arcs.isEmpty()) {
            return OptionalDouble.empty();
        }
        double asserted = assertedAlternative(f, arcs.get(), closure);
        if (asserted < 0) {
            return OptionalDouble.empty();
        }
        if (asserted == 1.0) {
            return OptionalDouble.of(1.0);
        }
        OptionalDouble r = closure.reach(arcs.get().targets(), arcs.get().p(), f.getObject(), this::probability);
        return r.isEmpty() ? r : OptionalDouble.of(org.probmat.prob.Probability.union(asserted, r.getAsDouble()));
    }

    /** As {@link #reach}, as an estimate from the core back end where a core exceeds the limits of the store. */
    private java.util.Optional<Estimate> reachEstimate(Triple f, ReachRelations.Shape shape) {
        ClosureLineage closure = closures.get(shape.transitive());
        if (closure == null || !closure.independent(this::probability)) {
            return java.util.Optional.empty();
        }
        java.util.Optional<ReachArcs> arcs = reachArcs(f.getSubject(), shape, closure);
        if (arcs.isEmpty()) {
            return java.util.Optional.empty();
        }
        double asserted = assertedAlternative(f, arcs.get(), closure);
        if (asserted < 0) {
            return java.util.Optional.empty();
        }
        if (asserted == 1.0) {
            return java.util.Optional.of(Estimate.exact(1.0));
        }
        java.util.Optional<Estimate> r = closure.reachEstimate(arcs.get().targets(), arcs.get().p(), f.getObject(),
                this::probability);
        if (r.isEmpty() || asserted == 0.0) {
            return r;
        }
        Estimate e = r.get();
        if (e.isExact()) {
            double v = org.probmat.prob.Probability.union(asserted, e.lower());
            return java.util.Optional.of(new Estimate(v, v, e.method()));
        }
        double lo = org.probmat.prob.Probability.unionLower(asserted, e.lower());
        double hi = org.probmat.prob.Probability.unionUpper(asserted, e.upper());
        return java.util.Optional.of(e.method() == Estimate.Method.BOUNDS ? Estimate.bounds(lo, hi) : Estimate.approx(lo, hi));
    }

    /**
     * The probability of f as an asserted triple, 0 when it is not asserted, and -1 when it is uncertain and also
     * occurs in the lineage of an arc or an edge, which makes it dependent on them.
     */
    private double assertedAlternative(Triple f, ReachArcs arcs, ClosureLineage closure) {
        if (!abox.isAsserted(f)) {
            return 0.0;
        }
        if (abox.isCertain(f)) {
            return 1.0;
        }
        if (arcs.variables().contains(f) || closure.edgeVariables().contains(f)) {
            return -1.0;
        }
        return abox.probability(f);
    }

    /**
     * The arcs of the reach graph of subject e: the distinct objects c of the facts P(e, c) with P a first-edge relation,
     * each with the probability of the union of the lineages of these facts. Empty when a lineage is not complete, or
     * when two arcs, or an arc and an edge of the transitive relation, share an uncertain asserted triple. Cached per
     * relation and subject; the cache is emptied when it grows beyond a bound.
     */
    private java.util.Optional<ReachArcs> reachArcs(Node e, ReachRelations.Shape shape, ClosureLineage closure) {
        List<Object> key = List.of(shape.relation(), e);
        java.util.Optional<ReachArcs> cached = reachArcs.get(key);
        if (cached != null) {
            return cached;
        }
        java.util.Optional<ReachArcs> value = computeReachArcs(e, shape, closure);
        if (reachArcs.size() >= 1 << 18) {
            reachArcs.clear();
        }
        reachArcs.put(key, value);
        return value;
    }

    private java.util.Optional<ReachArcs> computeReachArcs(Node e, ReachRelations.Shape shape, ClosureLineage closure) {
        Map<Node, List<Set<Triple>>> byTarget = new LinkedHashMap<>();
        for (Node p : shape.arcs()) {
            var facts = materialized.find(e, p, Node.ANY);
            try {
                while (facts.hasNext()) {
                    Triple t = facts.next();
                    Set<Set<Triple>> l;
                    try {
                        l = clauses(t);
                    } catch (NotComputed incomplete) {
                        return java.util.Optional.empty();
                    }
                    byTarget.computeIfAbsent(t.getObject(), k -> new ArrayList<>()).addAll(l);
                }
            } finally {
                facts.close();
            }
        }
        List<Node> targets = new ArrayList<>();
        double[] p = new double[byTarget.size()];
        Set<Triple> used = new HashSet<>();
        Set<Triple> edges = closure.edgeVariables();
        int i = 0;
        for (Map.Entry<Node, List<Set<Triple>>> en : byTarget.entrySet()) {
            Set<Set<Triple>> event = withoutCertainFacts(minimizeClauses(en.getValue()));
            targets.add(en.getKey());
            if (event.contains(Set.of())) {
                p[i++] = 1.0;
                continue;
            }
            event = minimizeClauses(new ArrayList<>(event));
            Set<Triple> vars = new HashSet<>();
            event.forEach(vars::addAll);
            for (Triple v : vars) {
                if (edges.contains(v) || !used.add(v)) {
                    return java.util.Optional.empty();
                }
            }
            p[i++] = Math.max(0.0, Math.min(1.0, probability(event)));
        }
        return java.util.Optional.of(new ReachArcs(List.copyOf(targets), p, Set.copyOf(used)));
    }

    /** The arcs of a reach graph: their targets, probabilities and uncertain asserted triples. */
    private record ReachArcs(List<Node> targets, double[] p, Set<Triple> variables) {}

    /** The value of the SPARQL plan; every fact of the relation in the materialization must have one. */
    private double planValue(Triple f, Relation r) {
        Double v = planValues.get(f);
        if (v == null) {
            throw new IllegalStateException("the plan of " + r.name() + " returns no value for " + f);
        }
        return v;
    }

    Relation relation(Triple f) {
        Relation r = plans.relationOf(f);
        if (r == null) {
            throw new IllegalArgumentException("no plan for " + f);
        }
        return r;
    }

    /** The active relation plan, including any paired ABox-equality variant. */
    public Relation planFor(Triple f) { return plans.relationOf(f); }

    /** Probability of an event referenced by the engine's recorded lineage. */
    public double eventProbability(Triple event) { return abox.probability(event); }

    /** Certain-core consequences are also certain events in the recorded representation. */
    public boolean certainFact(Triple fact) { return abox.isAsserted(fact) && abox.isCertain(fact); }

    /** The probability route actually selected for this fact. */
    public String route(Triple fact) {
        if (lineageOnly) return "lineage_control";
        Relation r = relation(fact);
        if (safeLineage.contains(r.name())) return "safe_lineage";
        if (r.kind() == Kind.GUARDED) return guardHolds(fact) ? "guarded_fast" : "guarded_lineage";
        if (r.kind() == Kind.CLOSURE && (closureModuleOff || closureLineageFallbacks.contains(fact))) return "closure_lineage";
        if (r.kind() == Kind.LINEAGE && reachShapes.containsKey(r.name()) && !reachFallbacks.contains(fact)) return "reach";
        return r.kind().name().toLowerCase(java.util.Locale.ROOT);
    }

    /**
     * The complete lineage of f as a minimal DNF over asserted triples. Safe and guarded relations can recover it
     * from their rewriting even when their firings were omitted. Bundles without rewritings replay the rules
     * with complete recording on first request. A missing fact is false; an incomplete lineage raises NotComputed.
     * The fixpoint {@link LineageDnf}
     * takes the triples of transitive properties from the closure module, whose derivations the recorder never
     * sees; the DAG would treat an asserted transitive triple as a plain leaf. Elsewhere the DAG and the fixpoint
     * agree, including on cycles through derivations with several body triples, which the tests check.
     */
    public Dnf lineageDnf(Triple f) {
        if (!materialized.contains(f)) return Dnf.of(List.of(), List.of());
        if (closureProofs != null && abox.isAsserted(f) && abox.isCertain(f)) {
            return Dnf.of(List.of(), List.of(new BitSet()));
        }
        Set<Set<Triple>> closure = closureLineage(f);
        if (closure != null) {
            return dnf(closure);
        }
        if (closureProofs != null) return targetLineage(f);
        Relation r = plans.relationOf(f);
        if (!recordingScope.covers(f)) {
            if (r != null && (r.kind() == Kind.SAFE || r.kind() == Kind.GUARDED) && plans.planFile(r.name()) != null) {
                return dnf(rewritingClauses(f, r));
            }
            return completeLineage(f);
        }
        ensureFixpoint();
        if (!fixpoint.covers(f)) {
            return completeLineage(f);
        }
        if (!fixpoint.isComplete(f)) {
            throw new NotComputed("the lineage of " + f + " is incomplete: it exceeds " + cap
                    + " terms or an intermediate expansion budget, depends on a closure pair beyond its limit, "
                    + "or depends on a triple without lineage");
        }
        List<Triple> vars = new ArrayList<>();
        List<BitSet> terms = new ArrayList<>();
        fixpoint.compact(f, vars, terms);
        return Dnf.of(vars, terms);
    }

    /** Plans without a rewriting need one replay with complete recording, shared by later queries. */
    private synchronized Dnf completeLineage(Triple fact) {
        if (queryLineage == null) {
            // The constructor replays the same graph for every target. Only its global
            // proof limit is reusable. Keep timeouts and per-target failures local.
            int limit = LineageRecorder.configuredProofLimit();
            if (replayLimit != null && replayLimit.isRecordedProofLimit(limit)) throw replayLimit;
            replayLimit = null;
            try {
                queryLineage = new ProbMatEngine(plans, seedInput, rules, true);
            } catch (NotComputed e) {
                if (e.isRecordedProofLimit(limit)) replayLimit = e;
                throw e;
            }
        }
        return queryLineage.lineageDnf(fact);
    }

    private synchronized void ensureFixpoint() {
        if (fixpoint != null) return;
        long start = System.nanoTime();
        LineageRecorder source = recorder;
        if (closureProofs != null) {
            List<Triple> targets = new ArrayList<>();
            materialized.find().forEachRemaining(t -> targets.add(closureProofs.normalize(t)));
            source = closureProofs.forTargets(recorder, targets, t -> abox.isAsserted(t) && abox.isCertain(t));
        }
        fixpoint = LineageDnf.build(source, abox::isAsserted, this::closureLineageOrNull,
                this::ofTransitiveProperty, cap, null,
                plans.fullLineage() ? t -> abox.isAsserted(t) && abox.isCertain(t) : t -> false);
        timings.merge("lineage_s", (System.nanoTime() - start) / 1e9, Double::sum);
    }

    private synchronized Dnf targetLineage(Triple fact) {
        Triple root = closureProofs.normalize(fact);
        Dnf cached = targetLineages.get(root);
        if (cached != null) return cached;
        String limited = targetLimits.get(root);
        if (limited != null) throw new NotComputed(limited);
        if (!materialized.contains(fact)) return Dnf.of(List.of(), List.of());
        long start = System.nanoTime();
        try {
            LineageRecorder selected = closureProofs.forTargets(recorder, List.of(root),
                    t -> abox.isAsserted(t) && abox.isCertain(t));
            timings.merge("requested_lineage_queries", 1.0, Double::sum);
            timings.merge("requested_lineage_firings", (double) selected.log().firingCount(), Double::sum);
            timings.merge("requested_lineage_triples", (double) selected.dictionary().size(), Double::sum);
            LineageDnf value = LineageDnf.build(selected, abox::isAsserted, null, t -> false, cap,
                    new int[] {selected.dictionary().lookup(root)}, t -> abox.isAsserted(t) && abox.isCertain(t));
            if (!value.isComplete(root)) throw new NotComputed("Requested lineage exceeds its expansion budget: " + fact);
            List<Triple> variables = new ArrayList<>();
            List<BitSet> terms = new ArrayList<>();
            value.compact(root, variables, terms);
            Dnf result = Dnf.of(variables, terms);
            cache(targetLineages, root, result);
            return result;
        } catch (NotComputed ex) {
            cache(targetLimits, root, ex.getMessage());
            throw ex;
        } finally {
            timings.merge("lineage_s", (System.nanoTime() - start) / 1e9, Double::sum);
        }
    }

    private static <T> void cache(Map<Triple, T> cache, Triple key, T value) {
        if (cache.size() >= 64) cache.remove(cache.keySet().iterator().next());
        cache.put(key, value);
    }

    private static BitSet bit(int i) {
        BitSet b = new BitSet();
        b.set(i);
        return b;
    }

    /** Pr(f) from the recorded lineage: read-once in linear time, otherwise exactly by Shannon expansion. */
    double lineageProbability(Triple f) {
        if (!skipReadOnce.isEmpty() && skipReadOnce.contains(relation(f).name())) {
            return exactProbability(lineageDnf(f));
        }
        return probability(lineageDnf(f));
    }

    /** Pr of a DNF over asserted triples: read-once in linear time, otherwise exactly by Shannon expansion. */
    public double probability(Dnf d) {
        if (d.terms().isEmpty()) {
            return 0.0;
        }
        ReadOnce.Result ro = ReadOnce.test(d, cap);
        if (ro.verdict() == ReadOnce.Verdict.READ_ONCE) {
            return ro.formula().probability(abox::probability);
        }
        return exactProbability(d);
    }

    /** Exact control for a prebuilt DNF, bypassing only the read-once recognizer. */
    public double exactProbability(Dnf d) {
        if (d.terms().isEmpty()) return 0.0;
        double[] p = new double[d.variables().size()];
        for (int i = 0; i < p.length; i++) {
            p[i] = abox.probability(d.variables().get(i));
        }
        return ExactDnf.probability(d.terms(), p);
    }

    /**
     * The fixpoint DNF of every recorded triple whose lineage involves no triple of a transitive property, for
     * cross-checks against the DAG.
     */
    public Map<Triple, Set<Set<Triple>>> fixpointClauses() {
        ensureFixpoint();
        int n = recorder.dictionary().size();
        boolean[] closureBelow = new boolean[n];
        for (int id = 0; id < n; id++) {
            closureBelow[id] = ofTransitiveProperty(recorder.dictionary().triple(id));
        }
        boolean changed = true;
        while (changed) {
            changed = false;
            for (int id = 0; id < n; id++) {
                if (closureBelow[id]) {
                    continue;
                }
                for (int k = 0; k < recorder.log().derivationCount(id) && !closureBelow[id]; k++) {
                    int pos = recorder.log().derivation(id, k);
                    for (int i = 0; i < recorder.log().bodyLengthAt(pos); i++) {
                        if (closureBelow[recorder.log().bodyAt(pos, i)]) {
                            closureBelow[id] = true;
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
        Map<Triple, Set<Set<Triple>>> out = new HashMap<>();
        for (int id = 0; id < n; id++) {
            Triple t = recorder.dictionary().triple(id);
            if (!closureBelow[id] && fixpoint.isComplete(t)) {
                out.put(t, fixpoint.clauses(t));
            }
        }
        return out;
    }

    /** Whether the lineage of f is read-once, by the test of Golumbic et al. */
    public boolean readOnce(Triple f) {
        return isReadOnce(lineageDnf(f));
    }

    public boolean isReadOnce(Dnf d) {
        return d.terms().isEmpty() || ReadOnce.test(d, cap).verdict() == ReadOnce.Verdict.READ_ONCE;
    }

    /**
     * Pr(f) as {@link #probability(Triple)} where that is computed, otherwise from the core back end: a closure pair
     * with independent edges by {@link ClosureLineage#reliabilityEstimate}, any other lineage by
     * {@link DnfEstimator#beyondExact}. When the lineage of f is incomplete, because it exceeds the term cap, depends on
     * a closure pair beyond its limit or depends on a triple without lineage, the estimate is the sound interval of
     * {@link #incompleteEstimate}.
     * <p>
     * A closure pair of a full-lineage bundle has two exact routes, the reliability of its seed graph and its recorded
     * lineage. Once both have failed in this engine, the second by a limit or by the evaluation deadline, the estimate
     * does not expand the recorded lineage again: it is the reliability estimate of the seed graph.
     */
    public Estimate estimate(Triple f) {
        if (!closureBeyondExact.contains(f)) {
            try {
                return Estimate.exact(probability(f));
            } catch (NotComputed beyond) {
                // continue with the back end beyond the exact evaluation
            }
        }
        try {
            return beyondExact(f);
        } catch (NotComputed incomplete) {
            return incompleteEstimate(f);
        }
    }

    /**
     * Pr(f) beyond the exact evaluation: the reliability estimate of a closure pair or of the reach graph of a fact of
     * a reach relation, otherwise DnfEstimator.
     */
    private Estimate beyondExact(Triple f) {
        Relation r = relation(f);
        if (r.kind() == Kind.CLOSURE) {
            java.util.Optional<Estimate> e = closureReliabilityEstimate(f, r);
            if (e.isPresent()) {
                return e.get();
            }
        }
        ReachRelations.Shape shape = r.kind() == Kind.LINEAGE ? reachShapes.get(r.name()) : null;
        if (shape != null && !reachFallbacks.contains(f)) {
            java.util.Optional<Estimate> e = reachEstimate(f, shape);
            if (e.isPresent()) {
                return e.get();
            }
        }
        Dnf d = lineageDnf(f);
        double[] p = new double[d.variables().size()];
        for (int i = 0; i < p.length; i++) {
            p[i] = abox.probability(d.variables().get(i));
        }
        return DnfEstimator.beyondExact(d.terms(), p);
    }

    /**
     * Sound bounds on Pr(f) when the lineage of f is incomplete. The terms that the fixpoint keeps for f form a sub-DNF
     * of the lineage ({@link LineageDnf#isComplete}), so a lower bound on their probability is a lower bound on Pr(f),
     * and 1 is an upper bound. Without kept terms the interval is [0, 1].
     */
    private Estimate incompleteEstimate(Triple f) {
        Set<Set<Triple>> kept = keptClauses(f);
        if (kept.isEmpty()) {
            return Estimate.bounds(0.0, 1.0);
        }
        Dnf d = dnf(kept);
        double[] p = new double[d.variables().size()];
        for (int i = 0; i < p.length; i++) {
            p[i] = abox.probability(d.variables().get(i));
        }
        return Estimate.bounds(DnfEstimator.estimate(d.terms(), p).lower(), 1.0);
    }

    /** The terms that the fixpoint keeps for f, as clauses of asserted triples; empty if the fixpoint does not cover f. */
    private Set<Set<Triple>> keptClauses(Triple f) {
        Set<Set<Triple>> out = new LinkedHashSet<>();
        if (!recordingScope.covers(f)) {
            return out;
        }
        ensureFixpoint();
        if (fixpoint == null || !fixpoint.covers(f)) {
            return out;
        }
        List<Triple> vars = new ArrayList<>();
        List<BitSet> terms = new ArrayList<>();
        fixpoint.compact(f, vars, terms);
        for (BitSet b : terms) {
            Set<Triple> c = new LinkedHashSet<>();
            b.stream().forEach(i -> c.add(vars.get(i)));
            out.add(c);
        }
        return out;
    }

    /** Computes the estimates of the large blocks of every closure ahead, in parallel. */
    public void prepareEstimates() {
        for (ClosureLineage c : closures.values()) {
            c.prepareEstimates(this::probability);
        }
    }

    /** The counts of the core back end summed over the closures, then those of the external counter. */
    public Map<String, Number> estimateProfile() {
        Map<String, Number> m = new LinkedHashMap<>();
        for (ClosureLineage c : closures.values()) {
            c.estimateProfile().forEach((k, v) -> m.merge(k, v, (x, y) -> x.doubleValue() + y.doubleValue()));
        }
        ExternalCounter.statistics().forEach((k, v) -> m.put("counter_" + k, v));
        org.probmat.closure.FactoringReliability.statistics().forEach((k, v) -> m.put("factoring_" + k, v));
        return m;
    }
}
