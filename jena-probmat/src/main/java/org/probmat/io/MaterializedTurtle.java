package org.probmat.io;

import java.io.BufferedWriter;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.OptionalDouble;
import java.util.Set;

import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.riot.out.NodeFmtLib;
import org.apache.jena.vocabulary.RDF;
import org.probmat.engine.ProbMatEngine;
import org.probmat.plan.PlanSet;
import org.probmat.prob.Dnf;

/** Turtle 1.2 facts, probabilities and DNF proofs as cdt:List literals over the asserted facts. */
public final class MaterializedTurtle {
    public static final String NS = "http://ex.org/probmat#";
    public static final String LIST = "http://w3id.org/awslabs/neptune/SPARQL-CDTs/List";

    private MaterializedTurtle() {}

    public record Summary(long facts, long asserted, long proofs) {}

    /**
     * Writes a new file from an engine built with the supplied plans and input. Every fact has one blank-node identifier,
     * _:asserted_N for an input fact and _:derived_N otherwise. Its proof is one cdt:List of alternatives, each a list
     * of asserted facts that hold together; an empty inner list is true. Limits propagate to the caller and
     * leave no completed output.
     */
    public static Summary write(PlanSet plans, AnnotatedGraph input, ProbMatEngine engine, Path destination)
            throws IOException {
        Path target = destination.toAbsolutePath().normalize();
        if (Files.exists(target)) throw new IllegalArgumentException("Output already exists: " + target);
        Files.createDirectories(target.getParent());
        Path staging = Files.createTempFile(target.getParent(), ".probmat-turtle-", ".tmp");
        try {
            Summary summary;
            try (BufferedWriter out = Files.newBufferedWriter(staging)) {
                summary = new Writer(out, input, engine).write(plans);
            }
            Files.move(staging, target);
            return summary;
        } finally {
            Files.deleteIfExists(staging);
        }
    }

    private static final class Writer {
        private final BufferedWriter out;
        private final AnnotatedGraph input;
        private final ProbMatEngine engine;
        private final Map<Triple, Integer> asserted = new LinkedHashMap<>();
        private long derived;
        private long proofs;

        Writer(BufferedWriter out, AnnotatedGraph input, ProbMatEngine engine) {
            this.out = out;
            this.input = input;
            this.engine = engine;
            for (Triple fact : input.probabilities().keySet()) {
                if (!engine.graph().contains(fact)) throw new IllegalArgumentException("Input fact missing from materialization: " + fact);
                asserted.put(fact, asserted.size() + 1);
            }
        }

        Summary write(PlanSet plans) throws IOException {
            out.write("@prefix rdf: <" + RDF.getURI() + "> .\n");
            out.write("@prefix pm: <" + NS + "> .\n");
            out.write("@prefix cdt: <" + LIST.substring(0, LIST.length() - 4) + "> .\n\n");
            Node bottom = ProbMatEngine.bottomNode(plans);
            out.write("_:export a pm:Materialization ;\n");
            out.write("    pm:consistencyProb " + number(engine.consistency()) + " ;\n");
            out.write("    pm:conditioningDefined " + engine.consistent() + " ;\n");
            out.write("    pm:contradiction " + term(Triple.create(bottom, bottom, bottom)) + " .\n\n");
            var materialized = engine.graph().find();
            try {
                while (materialized.hasNext()) fact(materialized.next());
            } finally { materialized.close(); }
            out.write("_:export pm:factCount " + (asserted.size() + derived) + " ; pm:assertedCount " + asserted.size()
                    + " ; pm:proofCount " + proofs + " .\n");
            return new Summary(asserted.size() + derived, asserted.size(), proofs);
        }

        private void fact(Triple fact) throws IOException {
            Dnf lineage = engine.lineageDnf(fact);
            List<Set<Triple>> clauses = clauses(lineage);
            double probability = engine.probability(lineage);
            OptionalDouble conditional = engine.conditionalProbability(clauses, () -> probability);
            boolean input = this.input.isAsserted(fact);
            out.write(NodeFmtLib.strNT(fact) + "\n");
            out.write((input ? "_:asserted_" + asserted.computeIfAbsent(fact, f -> asserted.size() + 1)
                    : "_:derived_" + (++derived)) + " a pm:MaterializedFact ;\n");
            out.write("    rdf:reifies " + term(fact) + " ;\n");
            out.write("    pm:asserted " + input + " ;\n");
            if (input) out.write("    pm:prob " + number(this.input.probability(fact)) + " ;\n");
            out.write("    pm:marginalProb " + number(probability) + " ;\n");
            if (conditional.isPresent()) out.write("    pm:conditionalProb " + number(conditional.getAsDouble()) + " ;\n");
            StringBuilder list = new StringBuilder("[");
            for (Set<Triple> clause : clauses) {
                List<Integer> ids = new ArrayList<>();
                for (Triple event : clause) {
                    if (this.input.probabilities().containsKey(event)) ids.add(asserted.get(event));
                    else if (engine.eventProbability(event) != 1.0) {
                        throw new IllegalArgumentException("Lineage contains an event absent from the supplied input: " + event);
                    }
                }
                ids.sort(null);
                list.append(list.length() == 1 ? "[" : ",[");
                proofs++;
                for (int i = 0; i < ids.size(); i++) list.append(i == 0 ? "_:asserted_" : ",_:asserted_").append(ids.get(i));
                list.append(']');
            }
            out.write("    pm:proof \"" + list + "]\"^^cdt:List .\n\n");
        }

    }

    private static List<Set<Triple>> clauses(Dnf dnf) {
        List<Set<Triple>> result = new ArrayList<>();
        for (BitSet term : dnf.terms()) {
            Set<Triple> clause = new LinkedHashSet<>();
            term.stream().forEach(i -> clause.add(dnf.variables().get(i)));
            result.add(clause);
        }
        return result;
    }

    private static String term(Triple triple) {
        return NodeFmtLib.strNT(NodeFactory.createTripleTerm(triple));
    }

    private static String number(double value) {
        if (!Double.isFinite(value) || value < 0 || value > 1) throw new IllegalArgumentException("Invalid probability: " + value);
        return Double.toString(value);
    }
}
