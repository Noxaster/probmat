package org.probmat.closure;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.shared.AddDeniedException;
import org.apache.jena.shared.DeleteDeniedException;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

public class TestMaterializationSnapshot {
    @TempDir
    Path temporary;

    private static Triple type(String subject, int cls) {
        return Triple.create(NodeFactory.createURI("urn:" + subject), RDF.type.asNode(),
                NodeFactory.createURI("urn:C" + cls));
    }

    private static List<Rule> chain(int count) {
        List<Rule> rules = new ArrayList<>();
        for (int i = 0; i < count - 1; i++) {
            rules.add(Rule.parseRule("[c" + i + ": (?x <" + RDF.type.getURI() + "> <urn:C" + i
                    + ">) -> (?x <" + RDF.type.getURI() + "> <urn:C" + (i + 1) + ">)]"));
        }
        return rules;
    }

    @Test
    @Timeout(100)
    public void longHierarchyDoesNotRetainEveryAncestorSet() throws Exception {
        Path log = temporary.resolve("hierarchy.log");
        String java = Path.of(System.getProperty("java.home"), "bin", "java").toString();
        String cp = System.getProperty("surefire.test.class.path", System.getProperty("java.class.path"));
        Process child = new ProcessBuilder(java, "-Xmx96m", "-Dprobmat.classHierarchy=true",
                "-Dprobmat.classView=true", "-cp", cp, getClass().getName())
                .redirectErrorStream(true).redirectOutput(log.toFile()).start();
        try {
            assertTrue(child.waitFor(90, TimeUnit.SECONDS), "hierarchy probe timed out");
            assertEquals(0, child.exitValue(), Files.readString(log));
        } finally {
            child.destroyForcibly();
        }
    }

    public static void main(String[] args) {
        int count = 7000;
        Graph input = GraphMemFactory.createDefaultGraph();
        for (int i = 0; i < count; i++) {
            input.add(type("all", i));
        }
        input.add(type("first", 0));
        input.add(type("overlap", 0));
        input.add(type("overlap", count / 2));
        TransitiveMaterializer tm = new TransitiveMaterializer(chain(count), input, null);
        tm.run();
        assertEquals(count - 1.0, tm.profile().get("class_rules_left_out"));
        assertEquals(2.0 * count - 3, tm.profile().get("class_view_triples"));
        assertEquals(3 * count, tm.materialization().size());
        for (String subject : List.of("all", "first", "overlap")) {
            for (int i = 0; i < count; i++) {
                assertTrue(tm.materialization().contains(type(subject, i)));
            }
        }
    }

    @Test
    public void completedMaterializationsRejectUpdatesWithAndWithoutTheClassView() {
        String before = System.getProperty("probmat.classView");
        try {
            for (boolean view : List.of(false, true)) {
                System.setProperty("probmat.classView", Boolean.toString(view));
                Graph input = GraphMemFactory.createDefaultGraph();
                input.add(type("a", 0));
                TransitiveMaterializer tm = new TransitiveMaterializer(chain(3), input, null);
                tm.run();
                assertEquals(3, tm.materialization().size());
                Graph result = tm.materialization();
                assertFalse(result.getCapabilities().addAllowed());
                assertFalse(result.getCapabilities().deleteAllowed());
                var expected = new HashSet<>(result.find().toList());
                input.add(type("b", 0));
                assertFalse(result.contains(type("b", 0)));
                assertThrows(AddDeniedException.class, () -> tm.graph().add(type("b", 0)));
                assertThrows(DeleteDeniedException.class, () -> tm.graph().delete(type("a", 0)));
                assertThrows(AddDeniedException.class, () -> result.add(type("b", 0)));
                assertThrows(DeleteDeniedException.class, () -> result.delete(type("a", 0)));
                assertSame(tm.graph(), tm.run());
                assertSame(result, tm.materialization());
                assertEquals(expected, new HashSet<>(result.find().toList()));
                TransitiveMaterializer updated = new TransitiveMaterializer(chain(3), input, null);
                updated.run();
                assertEquals(6, updated.materialization().size(), "new inputs need a new materialization");
            }
        } finally {
            if (before == null) {
                System.clearProperty("probmat.classView");
            } else {
                System.setProperty("probmat.classView", before);
            }
        }
    }
}
