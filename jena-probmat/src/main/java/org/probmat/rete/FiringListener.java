package org.probmat.rete;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.BindingEnvironment;
import org.apache.jena.reasoner.rulesys.Rule;

/** Observer of the rule firings of a {@link RecordingInfGraph}. */
@FunctionalInterface
public interface FiringListener {

    /**
     * Called once per conclusion of every firing, including firings whose conclusion is already present.
     *
     * @param rule the rule as passed to {@link RecordingInfGraph#create}
     * @param env the bindings of the firing
     * @param head the conclusion
     * @param fresh whether the conclusion was absent when the body matched. Two firings that derive the same new
     *     conclusion before either is executed both report it as fresh.
     */
    void onFiring(Rule rule, BindingEnvironment env, Triple head, boolean fresh);

    /**
     * Whether the listener needs the firings whose conclusion is (x rdf:type c), for any x. When it answers false,
     * the materializer may skip the class rules into c and the classes that depend only on it
     * ({@link org.probmat.closure.ClassHierarchy}). The default needs every firing.
     */
    default boolean observesClass(Node c) {
        return true;
    }
}
