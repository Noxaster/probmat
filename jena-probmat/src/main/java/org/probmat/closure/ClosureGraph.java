package org.probmat.closure;

import java.util.List;

import org.apache.jena.graph.Capabilities;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.graph.impl.AllCapabilities;
import org.apache.jena.graph.impl.GraphBase;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.util.iterator.WrappedIterator;

/**
 * The materialization as a read-only graph: the triples of the RETE graph, and the pairs of the view closures, which
 * the closure module keeps as components or reachability lists instead of as triples. The two parts are disjoint, so
 * find, contains and size answer exactly as a graph with all closure pairs added would.
 */
public final class ClosureGraph extends GraphBase {
    private final Graph base;
    private final List<Closure> views;

    ClosureGraph(Graph base, List<Closure> views) {
        this.base = base;
        this.views = views;
    }

    /** The RETE graph. */
    public Graph base() {
        return base;
    }

    @SuppressWarnings("removal")
    @Override
    public Capabilities getCapabilities() {
        return AllCapabilities.updateNotAllowed;
    }

    /** The number of closure pairs that the closure module adds to the RETE graph. */
    public long viewPairs() {
        long n = 0;
        for (Closure c : views) {
            n += c.extra();
        }
        return n;
    }

    @Override
    protected ExtendedIterator<Triple> graphBaseFind(Triple m) {
        ExtendedIterator<Triple> it = base.find(m);
        Node p = m.getMatchPredicate();
        for (Closure c : views) {
            if (p == null || p.equals(c.p)) {
                it = it.andThen(WrappedIterator.create(c.extraPairs(m.getMatchSubject(), m.getMatchObject())));
            }
        }
        return it;
    }

    @Override
    protected boolean graphBaseContains(Triple t) {
        if (base.contains(t)) {
            return true;
        }
        if (t.isConcrete()) {
            for (Closure c : views) {
                if (c.p.equals(t.getPredicate()) && c.isExtraPair(t.getSubject(), t.getObject())) {
                    return true;
                }
            }
            return false;
        }
        return containsByFind(t);
    }

    @Override
    protected int graphBaseSize() {
        return (int) Math.min(Integer.MAX_VALUE, base.size() + viewPairs());
    }
}
