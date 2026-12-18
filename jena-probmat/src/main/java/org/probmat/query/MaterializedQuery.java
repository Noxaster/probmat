package org.probmat.query;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.query.Query;
import org.apache.jena.query.QueryFactory;
import org.apache.jena.sparql.algebra.Algebra;
import org.apache.jena.sparql.algebra.Op;
import org.apache.jena.sparql.algebra.op.Op1;
import org.apache.jena.sparql.algebra.op.Op2;
import org.apache.jena.sparql.algebra.op.OpBGP;
import org.apache.jena.sparql.algebra.op.OpDistinct;
import org.apache.jena.sparql.algebra.op.OpFilter;
import org.apache.jena.sparql.algebra.op.OpGraph;
import org.apache.jena.sparql.algebra.op.OpJoin;
import org.apache.jena.sparql.algebra.op.OpProject;
import org.apache.jena.sparql.algebra.op.OpSequence;
import org.apache.jena.sparql.algebra.op.OpTable;
import org.apache.jena.sparql.algebra.op.OpTriple;
import org.apache.jena.sparql.algebra.op.OpUnion;
import org.apache.jena.sparql.core.Var;
import org.apache.jena.sparql.engine.ExecutionContext;
import org.apache.jena.sparql.engine.binding.Binding;
import org.apache.jena.sparql.engine.binding.BindingBuilder;
import org.apache.jena.sparql.expr.Expr;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.prob.Dnf;

/** Probabilities of answer existence for positive SPARQL queries over a materialization. */
public final class MaterializedQuery {
    public static final Node METADATA = NodeFactory.createURI("urn:probmat:metadata");

    public record Limits(int maxTerms, int maxRows, long maxWork) {
        public Limits {
            if (maxTerms <= 0 || maxRows <= 0 || maxWork <= 0) throw new IllegalArgumentException("Query limits must be positive");
        }
        public static Limits defaults() { return new Limits(65536, 100000, 1000000); }
    }

    public interface Values {
        Map<String, Node> bindings();
        double probability();
        OptionalDouble conditioned();
    }

    private record GroundValue(double probability) implements Values {
        @Override public Map<String, Node> bindings() { return Map.of(); }
        @Override public OptionalDouble conditioned() { return OptionalDouble.of(probability); }
    }

    /** One answer tuple, its two probabilities, and its primitive-event lineage. */
    public record Answer(Map<String, Node> bindings, double probability, OptionalDouble conditioned,
                         List<Set<Triple>> lineage) implements Values {
        public Answer {
            bindings = Map.copyOf(bindings);
            lineage = lineage.stream().map(Set::copyOf).toList();
        }
    }

    private record Row(Binding binding, List<Set<Triple>> lineage) {}
    private final ProbMatEngine engine;
    private final Graph metadata;
    private final Limits limits;

    public MaterializedQuery(ProbMatEngine engine) {
        this(engine, GraphMemFactory.createDefaultGraph(), Limits.defaults());
    }

    public MaterializedQuery(ProbMatEngine engine, Graph metadata, Limits limits) {
        this.engine = engine;
        this.metadata = metadata;
        this.limits = limits;
    }

    /** Annotation statements describe the input; they are fixed metadata, not new random events. */
    public static Graph metadata(AnnotatedGraph input) {
        Graph result = GraphMemFactory.createDefaultGraph();
        input.source().find().forEachRemaining(t -> {
            if (!input.asserted().contains(t)) result.add(t);
        });
        return result;
    }

    public List<Answer> evaluate(String text) {
        Query query = QueryFactory.create(text);
        return evaluate(query, compile(query));
    }

    /** Probability-only output. Queries needing explicit lineage use evaluate. */
    public List<? extends Values> evaluateValues(String text) {
        Query query = QueryFactory.create(text);
        Op op = compile(query);
        if (query.isAskType() && op instanceof OpBGP bgp
                && bgp.getPattern().getList().stream().allMatch(Triple::isConcrete)
                && engine.consistent() && engine.conflicts().size() == 0) {
            double p = new GroundConjunction(engine, limits).probability(bgp.getPattern());
            return List.of(new GroundValue(p));
        }
        return evaluate(query, op);
    }

    private static Op compile(Query query) {
        if ((!query.isSelectType() && !query.isAskType()) || query.hasDatasetDescription()
                || query.hasLimit() || query.hasOffset() || query.hasOrderBy()
                || query.hasGroupBy() || query.hasHaving() || query.hasAggregators()) {
            throw new IllegalArgumentException("Use SELECT or ASK with supported positive graph patterns");
        }
        Op op = Algebra.compile(query);
        validate(op);
        return op;
    }

    private List<Answer> evaluate(Query query, Op op) {
        QueryLineage.Budget budget = new QueryLineage.Budget(limits);
        List<Row> rows = run(op, false, budget);
        List<Answer> answers = new ArrayList<>();
        if (query.isAskType()) {
            List<Set<Triple>> lineage = QueryLineage.FALSE;
            for (Row row : rows) lineage = QueryLineage.or(lineage, row.lineage(), budget);
            return List.of(answer(Map.of(), lineage));
        }
        for (Row row : merge(rows, budget)) {
            Map<String, Node> bindings = new LinkedHashMap<>();
            row.binding().forEach((var, node) -> bindings.put(var.getVarName(), node));
            answers.add(answer(bindings, row.lineage()));
        }
        return List.copyOf(answers);
    }

    /** A disjunction of conjunctions of ground facts, useful without a SPARQL parser. */
    public Answer facts(List<? extends List<Triple>> alternatives) {
        QueryLineage.Budget budget = new QueryLineage.Budget(limits);
        List<Set<Triple>> result = QueryLineage.FALSE;
        for (List<Triple> conjunction : alternatives) {
            List<Set<Triple>> term = QueryLineage.TRUE;
            for (Triple fact : conjunction) {
                if (!fact.isConcrete()) throw new IllegalArgumentException("Expected a ground fact: " + fact);
                term = QueryLineage.and(term, QueryLineage.clauses(engine.lineageDnf(fact)), budget);
            }
            result = QueryLineage.or(result, term, budget);
        }
        return answer(Map.of(), result);
    }

    private Answer answer(Map<String, Node> binding, List<Set<Triple>> lineage) {
        Dnf dnf = QueryLineage.dnf(lineage);
        double probability = engine.probability(dnf);
        return new Answer(binding, probability, engine.conditionalProbability(lineage, () -> probability), lineage);
    }

    private static void validate(Op op) {
        if (op instanceof OpBGP || op instanceof OpTriple) return;
        if (op instanceof OpTable table && table.isJoinIdentity()) return;
        if (op instanceof OpJoin || op instanceof OpUnion) {
            validate(((Op2) op).getLeft());
            validate(((Op2) op).getRight());
            return;
        }
        if (op instanceof OpSequence sequence) {
            sequence.getElements().forEach(MaterializedQuery::validate);
            return;
        }
        if (op instanceof OpGraph graph) {
            if (!graph.getNode().equals(METADATA)) throw new IllegalArgumentException("Only the metadata named graph is available");
            validate(graph.getSubOp());
            return;
        }
        if (op instanceof OpFilter filter) {
            filter.getExprs().forEach(MaterializedQuery::validate);
            validate(filter.getSubOp());
            return;
        }
        if (op instanceof OpProject || op instanceof OpDistinct) {
            validate(((Op1) op).getSubOp());
            return;
        }
        throw new IllegalArgumentException("Unsupported query operator: " + op.getName());
    }

    private static void validate(Expr expr) {
        if (expr.isVariable() || expr.isConstant()) return;
        Set<String> supported = Set.of("E_SameTerm", "E_Equals", "E_NotEquals", "E_LessThan", "E_LessThanOrEqual",
                "E_GreaterThan", "E_GreaterThanOrEqual", "E_LogicalAnd", "E_LogicalOr", "E_LogicalNot", "E_Bound",
                "E_IsIRI", "E_IsURI", "E_IsBlank", "E_IsLiteral");
        if (!expr.isFunction() || !supported.contains(expr.getClass().getSimpleName())) {
            throw new IllegalArgumentException("Unsupported query expression: " + expr);
        }
        expr.getFunction().getArgs().forEach(MaterializedQuery::validate);
    }

    private static List<Row> unit() {
        return List.of(new Row(BindingBuilder.create().build(), QueryLineage.TRUE));
    }

    private List<Row> run(Op op, boolean meta, QueryLineage.Budget budget) {
        if (op instanceof OpBGP bgp) {
            List<Row> rows = unit();
            for (Triple pattern : bgp.getPattern()) rows = match(rows, pattern, meta, budget);
            return rows;
        }
        if (op instanceof OpTriple triple) return match(unit(), triple.getTriple(), meta, budget);
        if (op instanceof OpTable) return unit();
        if (op instanceof OpJoin join) return join(run(join.getLeft(), meta, budget), run(join.getRight(), meta, budget), budget);
        if (op instanceof OpSequence sequence) {
            List<Row> rows = unit();
            for (Op child : sequence.getElements()) rows = join(rows, run(child, meta, budget), budget);
            return rows;
        }
        if (op instanceof OpUnion union) {
            List<Row> rows = new ArrayList<>(run(union.getLeft(), meta, budget));
            rows.addAll(run(union.getRight(), meta, budget));
            budget.rows(rows.size());
            return merge(rows, budget);
        }
        if (op instanceof OpGraph graph) return run(graph.getSubOp(), true, budget);
        if (op instanceof OpFilter filter) {
            return run(filter.getSubOp(), meta, budget).stream()
                    .filter(row -> filter.getExprs().isSatisfied(row.binding(), ExecutionContext.createForGraph(engine.graph()))).toList();
        }
        if (op instanceof OpDistinct distinct) return merge(run(distinct.getSubOp(), meta, budget), budget);
        if (op instanceof OpProject project) {
            List<Row> rows = new ArrayList<>();
            for (Row row : run(project.getSubOp(), meta, budget)) {
                BindingBuilder binding = BindingBuilder.create();
                for (Var var : project.getVars()) if (row.binding().contains(var)) binding.add(var, row.binding().get(var));
                rows.add(new Row(binding.build(), row.lineage()));
            }
            return merge(rows, budget);
        }
        throw new IllegalArgumentException("Unsupported query operator: " + op.getName());
    }

    private static List<Row> join(List<Row> left, List<Row> right, QueryLineage.Budget budget) {
        List<Row> result = new ArrayList<>();
        for (Row a : left) for (Row b : right) {
            budget.work();
            BindingBuilder binding = BindingBuilder.create(a.binding());
            var vars = b.binding().vars();
            boolean compatible = true;
            while (vars.hasNext()) {
                Var var = vars.next();
                if (!bind(var, b.binding().get(var), binding)) { compatible = false; break; }
            }
            if (compatible) result.add(new Row(binding.build(), QueryLineage.and(a.lineage(), b.lineage(), budget)));
            budget.rows(result.size());
        }
        return merge(result, budget);
    }

    private List<Row> match(List<Row> input, Triple pattern, boolean meta, QueryLineage.Budget budget) {
        List<Row> result = new ArrayList<>();
        Graph graph = meta ? metadata : engine.graph();
        for (Row row : input) {
            var matches = graph.find(bound(pattern.getSubject(), row.binding()), bound(pattern.getPredicate(), row.binding()),
                    bound(pattern.getObject(), row.binding()));
            try {
                while (matches.hasNext()) {
                    budget.work();
                    Triple fact = matches.next();
                    BindingBuilder binding = BindingBuilder.create(row.binding());
                    if (!bind(pattern.getSubject(), fact.getSubject(), binding)
                            || !bind(pattern.getPredicate(), fact.getPredicate(), binding)
                            || !bind(pattern.getObject(), fact.getObject(), binding)) continue;
                    List<Set<Triple>> lineage = meta ? row.lineage()
                            : QueryLineage.and(row.lineage(), QueryLineage.clauses(engine.lineageDnf(fact)), budget);
                    if (!lineage.isEmpty()) result.add(new Row(binding.build(), lineage));
                    budget.rows(result.size());
                }
            } finally { matches.close(); }
        }
        return merge(result, budget);
    }

    private static Node bound(Node node, Binding binding) {
        if (node.isVariable()) return binding.contains(Var.alloc(node)) ? binding.get(Var.alloc(node)) : Node.ANY;
        if (node.isTripleTerm() && !node.isConcrete()) return Node.ANY;
        return node;
    }

    private static boolean bind(Node pattern, Node value, BindingBuilder binding) {
        if (pattern.isVariable()) {
            Var var = Var.alloc(pattern);
            if (binding.contains(var)) return binding.get(var).equals(value);
            binding.add(var, value);
            return true;
        }
        if (pattern.isTripleTerm() && value.isTripleTerm()) {
            Triple a = pattern.getTriple(), b = value.getTriple();
            return bind(a.getSubject(), b.getSubject(), binding) && bind(a.getPredicate(), b.getPredicate(), binding)
                    && bind(a.getObject(), b.getObject(), binding);
        }
        return pattern.equals(value);
    }

    private static List<Row> merge(List<Row> rows, QueryLineage.Budget budget) {
        Map<Binding, List<Set<Triple>>> result = new LinkedHashMap<>();
        for (Row row : rows) {
            budget.work();
            result.merge(row.binding(), row.lineage(), (a, b) -> QueryLineage.or(a, b, budget));
        }
        budget.rows(result.size());
        return result.entrySet().stream().map(e -> new Row(e.getKey(), e.getValue())).toList();
    }
}
