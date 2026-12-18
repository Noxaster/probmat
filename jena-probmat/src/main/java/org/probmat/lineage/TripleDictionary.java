package org.probmat.lineage;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.apache.jena.graph.Triple;

/** Assigns consecutive int ids to triples. */
public final class TripleDictionary {
    private final Map<Triple, Integer> ids = new HashMap<>();
    private final List<Triple> triples = new ArrayList<>();

    /** Return the id of the triple, assigning a new id on first use. */
    public int id(Triple t) {
        Integer id = ids.get(t);
        if (id != null) {
            return id;
        }
        int fresh = triples.size();
        ids.put(t, fresh);
        triples.add(t);
        return fresh;
    }

    /** Return the id of the triple, or -1 if the triple has no id. */
    public int lookup(Triple t) {
        Integer id = ids.get(t);
        return id == null ? -1 : id;
    }

    public Triple triple(int id) {
        return triples.get(id);
    }

    public int size() {
        return triples.size();
    }
}
