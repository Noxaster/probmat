package org.probmat.closure;

import java.util.Arrays;
import java.util.Collections;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;

import org.apache.jena.graph.Capabilities;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.Triple;
import org.apache.jena.graph.impl.AllCapabilities;
import org.apache.jena.graph.impl.GraphBase;
import org.apache.jena.util.iterator.ExtendedIterator;
import org.apache.jena.util.iterator.WrappedIterator;

/**
 * The materialization as a read-only graph: a base graph, and the rdf:type triples of the dead classes that
 * {@link ClassHierarchy} keeps out of RETE, stored as the sorted class ids of each individual and the individuals of
 * each class. The two parts are disjoint, so find, contains and size answer as a graph with all these triples added
 * would.
 */
public final class ClassGraph extends GraphBase {
    private final Graph base;
    private final List<Node> subjects;
    private final Map<Node, Integer> subjectIndex;
    private final List<Node> classes;
    private final Map<Node, Integer> classIndex;
    private final int[][] classesOf;
    private final int[][] subjectsOf;
    private final long viewTriples;

    ClassGraph(Graph base, List<Node> subjects, Map<Node, Integer> subjectIndex, List<Node> classes,
               Map<Node, Integer> classIndex, int[][] classesOf, int[][] subjectsOf, long viewTriples) {
        this.base = base;
        this.subjects = subjects;
        this.subjectIndex = subjectIndex;
        this.classes = classes;
        this.classIndex = classIndex;
        this.classesOf = classesOf;
        this.subjectsOf = subjectsOf;
        this.viewTriples = viewTriples;
    }

    /** The materialization without the class view. */
    public Graph base() {
        return base;
    }

    @SuppressWarnings("removal")
    @Override
    public Capabilities getCapabilities() {
        return AllCapabilities.updateNotAllowed;
    }

    /** The number of rdf:type triples that the view adds to the base. */
    public long viewTriples() {
        return viewTriples;
    }

    private boolean inView(Node s, Node o) {
        Integer i = subjectIndex.get(s);
        Integer c = classIndex.get(o);
        return i != null && c != null && Arrays.binarySearch(classesOf[i], c) >= 0;
    }

    @Override
    protected ExtendedIterator<Triple> graphBaseFind(Triple m) {
        ExtendedIterator<Triple> it = base.find(m);
        Node p = concrete(m.getMatchPredicate());
        if (p != null && !p.equals(ClassHierarchy.TYPE)) {
            return it;
        }
        return it.andThen(WrappedIterator.create(view(concrete(m.getMatchSubject()), concrete(m.getMatchObject()))));
    }

    /** The node, or null for a wildcard: Node.ANY, as the match accessors already map it, or a variable. */
    private static Node concrete(Node n) {
        return n == null || !n.isConcrete() ? null : n;
    }

    private Iterator<Triple> view(Node s, Node o) {
        if (s != null && o != null) {
            return inView(s, o) ? List.of(Triple.create(s, ClassHierarchy.TYPE, o)).iterator()
                    : Collections.emptyIterator();
        }
        if (s != null) {
            Integer i = subjectIndex.get(s);
            return i == null ? Collections.emptyIterator() : new Pairs(i, i + 1, -1);
        }
        if (o != null) {
            Integer c = classIndex.get(o);
            return c == null || subjectsOf[c] == null ? Collections.emptyIterator() : new Pairs(0, 0, c);
        }
        return new Pairs(0, subjects.size(), -1);
    }

    /** The view triples of the subjects from..to-1, or the subjects of one class when cls is not negative. */
    private final class Pairs implements Iterator<Triple> {
        private final int to;
        private final int cls;
        private int s;
        private int k;
        private Triple next;

        Pairs(int from, int to, int cls) {
            this.s = from;
            this.to = to;
            this.cls = cls;
            advance();
        }

        private void advance() {
            next = null;
            if (cls >= 0) {
                int[] members = subjectsOf[cls];
                if (k < members.length) {
                    next = Triple.create(subjects.get(members[k++]), ClassHierarchy.TYPE, classes.get(cls));
                }
                return;
            }
            while (s < to) {
                int[] cs = classesOf[s];
                if (k < cs.length) {
                    next = Triple.create(subjects.get(s), ClassHierarchy.TYPE, classes.get(cs[k++]));
                    return;
                }
                s++;
                k = 0;
            }
        }

        @Override
        public boolean hasNext() {
            return next != null;
        }

        @Override
        public Triple next() {
            if (next == null) {
                throw new NoSuchElementException();
            }
            Triple t = next;
            advance();
            return t;
        }
    }

    @Override
    protected boolean graphBaseContains(Triple t) {
        if (base.contains(t)) {
            return true;
        }
        if (t.isConcrete()) {
            return ClassHierarchy.TYPE.equals(t.getPredicate()) && inView(t.getSubject(), t.getObject());
        }
        return containsByFind(t);
    }

    @Override
    protected int graphBaseSize() {
        return (int) Math.min(Integer.MAX_VALUE, base.size() + viewTriples);
    }
}
