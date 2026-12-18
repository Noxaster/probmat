package org.probmat.dataset;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.probmat.dataset.SmallDataset.Instance;
import org.probmat.dataset.SmallDataset.Truth;
import org.probmat.io.AnnotatedGraph;

/** Every abox.ttl of the dataset reads back as the asserted facts and probabilities of truth.json and facts.tsv. */
public class TestDatasetAnnotations {
    static Stream<Instance> all() {
        return SmallDataset.instances().stream();
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("all")
    public void annotationsMatchTruthAndTsv(Instance inst) {
        AnnotatedGraph a = AnnotatedGraph.read(inst.abox().toString());
        Truth truth = inst.truth();
        assertEquals(Set.copyOf(truth.aboxIds().values()), new HashSet<>(a.asserted().find().toList()),
                "asserted triples of " + inst);
        assertTrue(a.unannotated().isEmpty(), "every asserted fact of the dataset is annotated");
        for (Map.Entry<Triple, Double> e : truth.aboxProb().entrySet()) {
            assertEquals(e.getValue(), a.probability(e.getKey()), 1e-12, e.getKey().toString());
        }
        checkTsv(truth, a, SmallDataset.text(inst.dir().resolve("facts.tsv")).lines().toList());
        int certain = (int) truth.aboxProb().values().stream().filter(p -> p == 1.0).count();
        assertEquals(certain, a.certain().size());
    }

    static void checkTsv(Truth truth, AnnotatedGraph a, List<String> lines) {
        assertFalse(lines.isEmpty(), "missing TSV header");
        assertEquals("id\tsubject\tpredicate\tobject\tprob", lines.get(0));
        assertEquals(truth.aboxIds().size() + 1, lines.size());
        Set<String> seen = new HashSet<>();
        for (String line : lines.subList(1, lines.size())) {
            String[] c = line.split("\t", -1);
            assertEquals(5, c.length, line);
            assertTrue(seen.add(c[0]), "duplicate TSV id: " + c[0]);
            Triple t = truth.aboxIds().get(c[0]);
            assertNotNull(t, "unknown TSV id: " + c[0]);
            assertEquals(SmallDataset.fraction(c[4]), a.probability(t), 1e-12, line);
            assertEquals(t.getSubject().getLocalName(), c[1], line);
            assertEquals(t.getPredicate().equals(RDF.type.asNode()) ? "rdf:type" : t.getPredicate().getLocalName(), c[2], line);
            assertEquals(t.getObject().getLocalName(), c[3], line);
        }
        assertEquals(truth.aboxIds().keySet(), seen);
    }

    @Test
    public void tsvRejectsWrongFieldsAndMissingColumns() {
        Instance inst = new Instance("running", "paper");
        Truth truth = inst.truth();
        AnnotatedGraph a = AnnotatedGraph.read(inst.abox().toString());
        List<String> original = SmallDataset.text(inst.dir().resolve("facts.tsv")).lines().toList();
        for (int column : List.of(0, 1, 2, 3)) {
            List<String> lines = new ArrayList<>(original);
            String[] fields = lines.get(1).split("\t", -1);
            fields[column] = "wrong";
            lines.set(1, String.join("\t", fields));
            assertThrows(AssertionError.class, () -> checkTsv(truth, a, lines), "column " + column);
        }
        List<String> lines = new ArrayList<>(original);
        lines.set(1, lines.get(1).substring(0, lines.get(1).lastIndexOf('\t')));
        assertThrows(AssertionError.class, () -> checkTsv(truth, a, lines));
    }

    @Test
    public void tsvRejectsDuplicateIdsAndWrongHeaders() {
        Instance inst = new Instance("running", "paper");
        Truth truth = inst.truth();
        AnnotatedGraph a = AnnotatedGraph.read(inst.abox().toString());
        List<String> original = SmallDataset.text(inst.dir().resolve("facts.tsv")).lines().toList();
        List<String> duplicate = new ArrayList<>(original);
        duplicate.set(2, duplicate.get(1));
        assertThrows(AssertionError.class, () -> checkTsv(truth, a, duplicate));
        List<String> header = new ArrayList<>(original);
        header.set(0, "id\tsubject\tobject\tpredicate\tprob");
        assertThrows(AssertionError.class, () -> checkTsv(truth, a, header));
    }

    @Test
    public void allAnnotationsAreReifiers() {
        int reifiers = 0;
        int tripleTerms = 0;
        for (Instance inst : SmallDataset.instances()) {
            List<Integer> c = AnnotatedGraph.read(inst.abox().toString()).annotationCounts();
            reifiers += c.get(0);
            tripleTerms += c.get(1);
        }
        assertEquals(718, reifiers, "596 in the first nine families and 122 in the reach family");
        assertEquals(0, tripleTerms);
    }
}
