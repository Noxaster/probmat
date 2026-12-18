package org.probmat.prob;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.nio.file.Path;
import java.util.List;

import org.apache.jena.datatypes.xsd.XSDDatatype;
import org.apache.jena.graph.Graph;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.vocabulary.RDF;
import org.junit.jupiter.api.Test;
import org.probmat.RunningExample;
import org.probmat.dataset.SmallDataset;
import org.probmat.engine.ProbMatEngine;
import org.probmat.io.AnnotatedGraph;
import org.probmat.plan.PlanSet;

public class TestCounterAnnotations {
    private static void annotate(Graph graph, Triple fact, double p, boolean direct) {
        graph.add(fact);
        Node term = NodeFactory.createTripleTerm(fact);
        Node subject = direct ? term : NodeFactory.createBlankNode();
        if (!direct) {
            graph.add(Triple.create(subject, RDF.reifies.asNode(), term));
        }
        graph.add(Triple.create(subject, AnnotatedGraph.PROB,
                NodeFactory.createLiteralDT(Double.toString(p), XSDDatatype.XSDdouble)));
    }

    @Test
    public void countsRecordedProofsFromBothAnnotationFormsAndEqualDuplicates() {
        TestExternalCounter.assumeCounter();
        List<Triple> facts = List.of(RunningExample.w, RunningExample.l1, RunningExample.l2, RunningExample.r);
        double[] p = {0.5, 0.4, 0.6, 0.2};
        for (int mode = 0; mode < 4; mode++) {
            Graph graph = GraphMemFactory.createDefaultGraph();
            for (int i = 0; i < facts.size(); i++) {
                annotate(graph, facts.get(i), p[i], mode == 1 || mode == 2 && i % 2 == 0);
                if (mode == 3) {
                    annotate(graph, facts.get(i), p[i], true);
                    annotate(graph, facts.get(i), p[i], false);
                }
            }
            AnnotatedGraph abox = AnnotatedGraph.of(graph, AnnotatedGraph.PROB);
            ProbMatEngine engine = new ProbMatEngine(
                    PlanSet.read(Path.of("src/test/resources/probmat-small-plans/running")), abox, SmallDataset.rules("running"));
            var dnf = engine.lineageDnf(RunningExample.bottom);
            double[] probabilities = dnf.variables().stream().mapToDouble(abox::probability).toArray();
            long solved = ExternalCounter.statistics().get("solved").longValue();
            Estimate estimate = DnfEstimator.beyondExact(dnf.terms(), probabilities);
            assertEquals(Estimate.Method.EXTERNAL, estimate.method(), "annotation mode " + mode);
            assertEquals(0.076, estimate.lower(), 1e-12);
            assertEquals(0.924, engine.consistency(), 1e-12);
            assertEquals(solved + 1, ExternalCounter.statistics().get("solved").longValue());
            assertEquals(4, abox.probabilities().size());
        }
    }
}
