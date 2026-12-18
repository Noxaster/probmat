package org.probmat;

import java.util.List;

import org.apache.jena.graph.Graph;
import org.apache.jena.graph.Node;
import org.apache.jena.graph.NodeFactory;
import org.apache.jena.graph.Triple;
import org.apache.jena.reasoner.rulesys.Rule;
import org.apache.jena.graph.GraphMemFactory;
import org.apache.jena.vocabulary.RDF;

/**
 * A small example: worksAt o locatedIn -> worksIn, worksIn -> Employed,
 * Employed and Retired disjoint (bottom is the triple (ex:_bot ex:_bot ex:_bot)).
 */
public final class RunningExample {
    public static final String EX = "http://ex.org/o#";

    public static final Node alice = uri("alice");
    public static final Node uni = uri("uni");
    public static final Node dublin = uri("dublin");
    public static final Node ireland = uri("ireland");
    public static final Node worksAt = uri("worksAt");
    public static final Node locatedIn = uri("locatedIn");
    public static final Node worksIn = uri("worksIn");
    public static final Node Employed = uri("Employed");
    public static final Node Retired = uri("Retired");
    public static final Node bot = uri("_bot");

    public static final Triple w = Triple.create(alice, worksAt, uni);
    public static final Triple l1 = Triple.create(uni, locatedIn, dublin);
    public static final Triple l2 = Triple.create(uni, locatedIn, ireland);
    public static final Triple r = Triple.create(alice, RDF.type.asNode(), Retired);

    public static final Triple worksInDublin = Triple.create(alice, worksIn, dublin);
    public static final Triple worksInIreland = Triple.create(alice, worksIn, ireland);
    public static final Triple employedAlice = Triple.create(alice, RDF.type.asNode(), Employed);
    public static final Triple bottom = Triple.create(bot, bot, bot);

    public static final String RULES =
        "[worksIn: (?x <" + EX + "worksAt> ?y) (?y <" + EX + "locatedIn> ?z) -> (?x <" + EX + "worksIn> ?z)]\n"
      + "[employed: (?x <" + EX + "worksIn> ?z) -> (?x <" + RDF.type.getURI() + "> <" + EX + "Employed>)]\n"
      + "[disjoint: (?x <" + RDF.type.getURI() + "> <" + EX + "Employed>) (?x <" + RDF.type.getURI() + "> <" + EX + "Retired>) -> (<" + EX + "_bot> <" + EX + "_bot> <" + EX + "_bot>)]\n";

    private RunningExample() {}

    public static List<Rule> rules() {
        return Rule.parseRules(RULES);
    }

    /** The ABox with the four facts w, l1, l2 and r. */
    public static Graph abox() {
        Graph g = GraphMemFactory.createDefaultGraph();
        g.add(w);
        g.add(l1);
        g.add(l2);
        g.add(r);
        return g;
    }

    private static Node uri(String local) {
        return NodeFactory.createURI(EX + local);
    }
}
