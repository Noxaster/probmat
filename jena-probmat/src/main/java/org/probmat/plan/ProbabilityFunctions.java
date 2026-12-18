package org.probmat.plan;

import org.apache.jena.sparql.expr.NodeValue;
import org.apache.jena.sparql.function.FunctionBase1;
import org.apache.jena.sparql.function.FunctionRegistry;
import org.apache.jena.sparql.util.Context;

/** Stable logarithm and exponential operations used by generated probability aggregates. */
public final class ProbabilityFunctions {
    private static final String NS = "http://ex.org/probmat#";

    private ProbabilityFunctions() {}

    /** Registers only in the query's context, preserving other functions and the global registry. */
    public static void install(Context context) {
        FunctionRegistry inherited = FunctionRegistry.get(context);
        FunctionRegistry registry = FunctionRegistry.createFrom(inherited != null ? inherited : FunctionRegistry.get());
        registry.put(NS + "log1m", LogComplement.class);
        registry.put(NS + "oneMinusExp", OneMinusExp.class);
        FunctionRegistry.set(context, registry);
    }

    public static final class LogComplement extends FunctionBase1 {
        @Override
        public NodeValue exec(NodeValue value) {
            return NodeValue.makeDouble(Math.log1p(-value.getDouble()));
        }
    }

    public static final class OneMinusExp extends FunctionBase1 {
        @Override
        public NodeValue exec(NodeValue value) {
            return NodeValue.makeDouble(-Math.expm1(value.getDouble()));
        }
    }
}
