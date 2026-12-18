package org.probmat.plan;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.apache.jena.atlas.json.JSON;
import org.apache.jena.atlas.json.JsonArray;
import org.apache.jena.atlas.json.JsonObject;
import org.apache.jena.atlas.json.JsonValue;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.vocabulary.RDF;
import org.probmat.io.AnnotatedGraph;
import org.probmat.prob.Probability;
import org.probmat.plan.PlanSet.Relation;

/**
 * The lifted plan of a safe or guarded relation, read from the {@code <relation>.plan.json} file that plangen writes
 * next to the SPARQL query, and evaluated directly on the annotated triples instead of in ARQ. The evaluation follows
 * the SPARQL rendering of the plan node by node:
 * <ul>
 * <li>fact: the probability of an asserted triple, 0 for any other triple;</li>
 * <li>or and and: the independent union 1 - prod (1 - p) and the product;</li>
 * <li>sum: inclusion-exclusion with the coefficients of the plan;</li>
 * <li>shannon: the expansion p(g) hi + (1 - p(g)) lo on a ground fact g;</li>
 * <li>project: the independent union over the individuals that a new constant can take, which are the individuals
 * that match one of the anchors (the atoms of a CQ that link the new constant to the constants in scope) and differ
 * from every constant in scope.</li>
 * </ul>
 * A binary relation has a second plan for the answers (a, a), which the generator shatters off. The file also holds
 * the minimized rewriting of the relation, which {@link RewritingLineage} uses.
 */
public final class LiftedPlans {
    private final Plan plan;
    private final Plan planEq;
    private final List<List<PlanSet.Atom>> ucq;
    private final List<List<PlanSet.Atom>> ucqEq;
    private final int slots;

    private LiftedPlans(Plan plan, Plan planEq, List<List<PlanSet.Atom>> ucq, List<List<PlanSet.Atom>> ucqEq, int slots) {
        this.plan = plan;
        this.planEq = planEq;
        this.ucq = ucq;
        this.ucqEq = ucqEq;
        this.slots = slots;
    }

    /** Read a plan file; the relations of its atoms are local names in the namespace. */
    public static LiftedPlans read(Path file, String namespace) {
        JsonObject o = JSON.read(file.toString());
        Parser p = new Parser(namespace);
        Plan plan = p.plan(o.get("plan"));
        Plan planEq = o.hasKey("plan_eq") && !o.get("plan_eq").isNull() ? p.plan(o.get("plan_eq")) : null;
        return new LiftedPlans(plan, planEq, ucq(o.get("ucq")), o.hasKey("ucq_eq") ? ucq(o.get("ucq_eq")) : null,
                p.maxSlot + 1);
    }

    private static List<List<PlanSet.Atom>> ucq(JsonValue v) {
        if (v == null || v.isNull()) {
            return null;
        }
        List<List<PlanSet.Atom>> out = new ArrayList<>();
        for (JsonValue cq : v.getAsArray()) {
            List<PlanSet.Atom> atoms = new ArrayList<>();
            for (JsonValue a : cq.getAsArray()) {
                JsonArray pair = a.getAsArray();
                List<String> terms = new ArrayList<>();
                for (JsonValue t : pair.get(1).getAsArray()) {
                    terms.add(t.getAsString().value());
                }
                atoms.add(new PlanSet.Atom(pair.get(0).getAsString().value(), List.copyOf(terms)));
            }
            out.add(List.copyOf(atoms));
        }
        return List.copyOf(out);
    }

    /** The minimized rewriting, with {@code #a} and {@code #c} for the answer. */
    public List<List<PlanSet.Atom>> ucq() {
        return ucq;
    }

    /** The minimized rewriting for the answers (a, a) of a binary relation, with {@code #a} only; null if unary. */
    public List<List<PlanSet.Atom>> ucqEq() {
        return ucqEq;
    }

    /** The probability of the answer a of a unary relation (c null), or (a, c) of a binary one. */
    public double probability(Node a, Node c, AnnotatedGraph abox) {
        Node[] env = new Node[slots];
        env[0] = a;
        Plan p = plan;
        if (c != null && c.equals(a)) {
            if (planEq == null) {
                throw new IllegalStateException("no plan for the answers (a, a)");
            }
            p = planEq;
        } else {
            env[1] = c;
        }
        return p.eval(env, new Data(abox));
    }

    /**
     * The probability of every fact of the relation in the materialization, except the facts whose subject is in
     * {@code skip}, such as the individuals that violate the guard of a guarded relation.
     */
    public static Map<Triple, Double> run(Relation r, LiftedPlans plan, Graph materialized, AnnotatedGraph abox,
                                          Set<Node> skip) {
        Map<Triple, Double> out = new LinkedHashMap<>();
        ExtendedIterator<Triple> facts = r.arity() == 1
                ? materialized.find(Node.ANY, RDF.type.asNode(), r.node())
                : materialized.find(Node.ANY, r.node(), Node.ANY);
        Data data = new Data(abox);
        Node[] env = new Node[plan.slots];
        while (facts.hasNext()) {
            Triple f = facts.next();
            if (skip.contains(f.getSubject())) {
                continue;
            }
            java.util.Arrays.fill(env, null);
            env[0] = f.getSubject();
            Plan p = plan.plan;
            if (r.arity() == 2) {
                if (f.getObject().equals(f.getSubject())) {
                    p = plan.planEq;
                } else {
                    env[1] = f.getObject();
                }
            }
            out.put(f, p.eval(env, data));
        }
        return out;
    }

    /** The annotated triples as the plans read them. */
    private static final class Data {
        final Map<Triple, Double> probability;
        final Graph asserted;

        Data(AnnotatedGraph abox) {
            this.probability = abox.probabilities();
            this.asserted = abox.asserted();
        }

        double probability(Triple t) {
            Double p = probability.get(t);
            return p == null ? 0.0 : p;
        }
    }

    /**
     * An atom of a plan, with its terms as slots of the environment: {@code #a} is slot 0, {@code #c} slot 1 and the
     * constant {@code #dK} of the K-th projection slot K + 1.
     */
    private static final class PlanAtom {
        final Node relation;
        final int[] slots;

        PlanAtom(Node relation, int[] slots) {
            this.relation = relation;
            this.slots = slots;
        }

        Triple triple(Node[] env) {
            return slots.length == 1 ? Triple.create(env[slots[0]], RDF.type.asNode(), relation)
                    : Triple.create(env[slots[0]], relation, env[slots[1]]);
        }

        /** The asserted triples that match the atom with the given slot unbound; the atom must use the slot. */
        ExtendedIterator<Triple> find(Graph g, Node[] env, int free) {
            if (slots[0] != free && (slots.length == 1 || slots[1] != free)) {
                throw new IllegalStateException("an anchor without the constant of its projection");
            }
            if (slots.length == 1) {
                return g.find(Node.ANY, RDF.type.asNode(), relation);
            }
            Node s = slots[0] == free ? Node.ANY : env[slots[0]];
            Node o = slots[1] == free ? Node.ANY : env[slots[1]];
            return g.find(s, relation, o);
        }

        /** The value of the free slot in a matching triple, or null if the atom uses the slot twice and they differ. */
        Node valueOf(Triple t, int free) {
            if (slots.length == 1) {
                return t.getSubject();
            }
            if (slots[0] == free && slots[1] == free) {
                return t.getSubject().equals(t.getObject()) ? t.getSubject() : null;
            }
            return slots[0] == free ? t.getSubject() : t.getObject();
        }
    }

    private abstract static class Plan {
        abstract double eval(Node[] env, Data data);
    }

    private static final class Const extends Plan {
        final double value;

        Const(double value) {
            this.value = value;
        }

        @Override
        double eval(Node[] env, Data data) {
            return value;
        }
    }

    private static final class Fact extends Plan {
        final PlanAtom atom;

        Fact(PlanAtom atom) {
            this.atom = atom;
        }

        @Override
        double eval(Node[] env, Data data) {
            return data.probability(atom.triple(env));
        }
    }

    private static final class Or extends Plan {
        final Plan[] children;

        Or(Plan[] children) {
            this.children = children;
        }

        @Override
        double eval(Node[] env, Data data) {
            double any = 0.0;
            for (Plan c : children) {
                double p = c.eval(env, data);
                if (p >= 1.0) {
                    return 1.0;
                }
                any = Probability.union(any, p);
            }
            return any;
        }
    }

    private static final class And extends Plan {
        final Plan[] children;

        And(Plan[] children) {
            this.children = children;
        }

        @Override
        double eval(Node[] env, Data data) {
            double all = 1.0;
            for (Plan c : children) {
                double p = c.eval(env, data);
                if (p == 0.0) {
                    return 0.0;
                }
                all *= p;
            }
            return all;
        }
    }

    private static final class Sum extends Plan {
        final int[] coefficients;
        final Plan[] children;

        Sum(int[] coefficients, Plan[] children) {
            this.coefficients = coefficients;
            this.children = children;
        }

        @Override
        double eval(Node[] env, Data data) {
            double sum = 0.0;
            for (int i = 0; i < children.length; i++) {
                sum += coefficients[i] * children[i].eval(env, data);
            }
            return sum;
        }
    }

    private static final class Shannon extends Plan {
        final PlanAtom atom;
        final Plan hi;
        final Plan lo;

        Shannon(PlanAtom atom, Plan hi, Plan lo) {
            this.atom = atom;
            this.hi = hi;
            this.lo = lo;
        }

        @Override
        double eval(Node[] env, Data data) {
            double p = data.probability(atom.triple(env));
            if (p == 0.0) {
                return lo.eval(env, data);
            }
            if (p == 1.0) {
                return hi.eval(env, data);
            }
            return p * hi.eval(env, data) + (1.0 - p) * lo.eval(env, data);
        }
    }

    private static final class Project extends Plan {
        final int slot;
        final PlanAtom[][] anchors;
        final Plan child;

        Project(int slot, PlanAtom[][] anchors, Plan child) {
            this.slot = slot;
            this.anchors = anchors;
            this.child = child;
        }

        @Override
        double eval(Node[] env, Data data) {
            Set<Node> candidates = new LinkedHashSet<>();
            for (PlanAtom[] anchor : anchors) {
                ExtendedIterator<Triple> it = anchor[0].find(data.asserted, env, slot);
                while (it.hasNext()) {
                    Node x = anchor[0].valueOf(it.next(), slot);
                    if (x == null || candidates.contains(x)) {
                        continue;
                    }
                    env[slot] = x;
                    boolean all = true;
                    for (int i = 1; i < anchor.length && all; i++) {
                        all = data.asserted.contains(anchor[i].triple(env));
                    }
                    env[slot] = null;
                    if (all) {
                        candidates.add(x);
                    }
                }
            }
            double any = 0.0;
            for (Node x : candidates) {
                if (inScope(x, env)) {
                    continue;
                }
                env[slot] = x;
                double p = child.eval(env, data);
                env[slot] = null;
                if (p >= 1.0) {
                    return 1.0;
                }
                any = Probability.union(any, p);
            }
            return any;
        }

        private static boolean inScope(Node x, Node[] env) {
            for (Node n : env) {
                if (n != null && n.equals(x)) {
                    return true;
                }
            }
            return false;
        }
    }

    private static final class Parser {
        final String namespace;
        final Map<String, Node> nodes = new LinkedHashMap<>();
        int maxSlot = 1;

        Parser(String namespace) {
            this.namespace = namespace;
        }

        int slot(String term) {
            int s;
            if (term.equals("#a")) {
                s = 0;
            } else if (term.equals("#c")) {
                s = 1;
            } else if (term.startsWith("#d")) {
                s = 1 + Integer.parseInt(term.substring(2));
            } else {
                throw new IllegalArgumentException("a plan term that is not a constant in scope: " + term);
            }
            maxSlot = Math.max(maxSlot, s);
            return s;
        }

        PlanAtom atom(JsonValue v) {
            JsonArray pair = v.getAsArray();
            JsonArray terms = pair.get(1).getAsArray();
            int[] slots = new int[terms.size()];
            for (int i = 0; i < slots.length; i++) {
                slots[i] = slot(terms.get(i).getAsString().value());
            }
            Node rel = nodes.computeIfAbsent(pair.get(0).getAsString().value(), n -> NodeFactory.createURI(org.probmat.planner.RuleModel.iri(namespace, n)));
            return new PlanAtom(rel, slots);
        }

        Plan[] plans(JsonValue v) {
            JsonArray a = v.getAsArray();
            Plan[] out = new Plan[a.size()];
            for (int i = 0; i < out.length; i++) {
                out[i] = plan(a.get(i));
            }
            return out;
        }

        Plan plan(JsonValue v) {
            JsonObject o = v.getAsObject();
            String k = o.get("k").getAsString().value();
            switch (k) {
                case "const":
                    return new Const(o.get("v").getAsNumber().value().doubleValue());
                case "fact":
                    return new Fact(atom(o.get("atom")));
                case "or":
                    return new Or(plans(o.get("c")));
                case "and":
                    return new And(plans(o.get("c")));
                case "sum": {
                    JsonArray terms = o.get("c").getAsArray();
                    int[] coef = new int[terms.size()];
                    Plan[] children = new Plan[terms.size()];
                    for (int i = 0; i < coef.length; i++) {
                        JsonArray t = terms.get(i).getAsArray();
                        coef[i] = t.get(0).getAsNumber().value().intValue();
                        children[i] = plan(t.get(1));
                    }
                    return new Sum(coef, children);
                }
                case "shannon":
                    return new Shannon(atom(o.get("atom")), plan(o.get("hi")), plan(o.get("lo")));
                case "project": {
                    int slot = slot(o.get("d").getAsString().value());
                    List<PlanAtom[]> anchors = new ArrayList<>();
                    Set<List<String>> seen = new LinkedHashSet<>();
                    for (JsonValue anc : o.get("anchors").getAsArray()) {
                        if (!seen.add(List.of(anc.toString()))) {
                            continue;
                        }
                        JsonArray atoms = anc.getAsArray();
                        PlanAtom[] list = new PlanAtom[atoms.size()];
                        for (int i = 0; i < list.length; i++) {
                            list[i] = atom(atoms.get(i));
                        }
                        anchors.add(list);
                    }
                    return new Project(slot, anchors.toArray(new PlanAtom[0][]), plan(o.get("c")));
                }
                default:
                    throw new IllegalArgumentException("unknown plan node " + k);
            }
        }
    }
}
