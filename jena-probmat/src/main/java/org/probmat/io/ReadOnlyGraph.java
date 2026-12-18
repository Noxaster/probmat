package org.probmat.io;

import org.apache.jena.graph.Capabilities;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.graph.impl.AllCapabilities;
import org.apache.jena.graph.impl.GraphBase;
import org.apache.jena.shared.DeleteDeniedException;
import org.apache.jena.shared.PrefixMapping;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.util.iterator.WrappedIterator;

/** Read-only graph access, including iterators; closing a view leaves its owner open. */
public final class ReadOnlyGraph extends GraphBase {
    private final Graph base;
    private final boolean snapshot;
    private final PrefixMapping prefixes;

    private ReadOnlyGraph(Graph base, boolean snapshot) {
        this.base = base;
        this.snapshot = snapshot;
        this.prefixes = PrefixMapping.Factory.create().setNsPrefixes(base.getPrefixMapping()).lock();
    }

    public static ReadOnlyGraph view(Graph graph) {
        return graph instanceof ReadOnlyGraph readOnly ? readOnly : new ReadOnlyGraph(graph, false);
    }

    /** Copy caller-owned data once; immutable snapshots can be shared by materializations. */
    public static ReadOnlyGraph copyOf(Graph graph) {
        if (graph instanceof ReadOnlyGraph readOnly && readOnly.snapshot) {
            return readOnly;
        }
        Graph copy = GraphMemFactory.createDefaultGraph();
        ExtendedIterator<Triple> it = graph.find();
        try {
            it.forEachRemaining(copy::add);
        } finally {
            it.close();
        }
        copy.getPrefixMapping().setNsPrefixes(graph.getPrefixMapping());
        return owned(copy);
    }

    /** Take ownership of a freshly built graph whose mutable reference is not exposed. */
    static ReadOnlyGraph owned(Graph graph) {
        return new ReadOnlyGraph(graph, true);
    }

    @Override
    public PrefixMapping getPrefixMapping() {
        return prefixes;
    }

    @SuppressWarnings("removal")
    @Override
    public Capabilities getCapabilities() {
        Capabilities capabilities = base.getCapabilities();
        return AllCapabilities.create(capabilities.sizeAccurate(), false, false, capabilities.handlesLiteralTyping());
    }

    @Override
    protected ExtendedIterator<Triple> graphBaseFind(Triple pattern) {
        return WrappedIterator.createNoRemove(base.find(pattern));
    }

    @Override
    protected boolean graphBaseContains(Triple triple) {
        return base.contains(triple);
    }

    @Override
    protected int graphBaseSize() {
        return base.size();
    }

    @Override
    public void clear() {
        throw new DeleteDeniedException("read-only graph");
    }

    @Override
    public void remove(Node s, Node p, Node o) {
        throw new DeleteDeniedException("read-only graph");
    }

    @Override
    public void close() {
        // The owner controls the lifetime of the backing graph.
    }
}
