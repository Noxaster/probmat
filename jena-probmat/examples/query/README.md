# Materialized facts in Turtle

From the repository root, after building `jena-probmat` and copying its runtime dependencies:

```bash
CP='jena-probmat/target/classes:jena-probmat/target/dependency/*'
java -cp "$CP" org.probmat.planner.PlanGenerator \
  jena-probmat/examples/query/tbox.ttl /tmp/student-plans
java -cp "$CP" org.probmat.dataset.BenchmarkRun \
  jena-probmat/examples/query /tmp/student-plans /tmp/student-run plans 100 all A
```

`BenchmarkRun` writes `materialized.ttl` to its output directory, beside `values.jsonl`, `result.json` and
`provenance/`. The file contains the original facts and every materialized fact, including those of the closure and
class-hierarchy views, in Turtle 1.2 with triple terms.

Every fact has one `pm:MaterializedFact` identifier, a blank node of the file: `_:asserted_N` for a fact of the
original input and `_:derived_N` for any other materialized fact. It carries:

| Predicate | Value |
| --- | --- |
| `rdf:reifies` | The fact's triple |
| `pm:asserted` | `true` for `asserted_N`, `false` for `derived_N` |
| `pm:prob` | The input probability; only on asserted facts |
| `pm:marginalProb` | Probability after all derivations |
| `pm:conditionalProb` | Probability conditioned on consistency; absent when Pr(cons) = 0 |
| `pm:proof` | One `cdt:List` of alternative proofs, each a list of asserted-fact identifiers |

The example ABox has Student(alice) with probability 0.5 and Scholar(alice) with probability 0.4. Both imply
Person(alice). Student and Person are described by:

```turtle
_:asserted_1 a pm:MaterializedFact ;
    rdf:reifies <<( :alice a :Student )>> ;
    pm:asserted true ;
    pm:prob 0.5 ;
    pm:marginalProb 0.5 ;
    pm:conditionalProb 0.5 ;
    pm:proof "[[_:asserted_1]]"^^cdt:List .

_:derived_1 a pm:MaterializedFact ;
    rdf:reifies <<( :alice a :Person )>> ;
    pm:asserted false ;
    pm:marginalProb 0.7 ;
    pm:conditionalProb 0.7 ;
    pm:proof "[[_:asserted_1],[_:asserted_2]]"^^cdt:List .
```

The outer list is a disjunction and each inner list a conjunction: `[[_:asserted_1,_:asserted_2],[_:asserted_3]]`
is `(asserted_1 AND asserted_2) OR asserted_3`. An empty inner list is a true proof, so `[[]]` is true and `[]` is
false. `cdt:List` is the composite list datatype `http://w3id.org/awslabs/neptune/SPARQL-CDTs/List`, which this
project's Jena parses. A blank-node label inside a list denotes the blank node with that label in the same file. In
ARQ, `UNFOLD(?proofs AS ?proof)` and then `UNFOLD(?proof AS ?fact)` enumerate the alternatives and their asserted
facts.

In a proof, an asserted fact stands for its input event, with probability `pm:prob`. The identifiers are shared
throughout the file, so two facts that mention `asserted_1` depend on the same event. Facts of the ontology and
certain facts, with probability one, may be left out of proofs. An asserted fact that can also be derived may have a
`pm:marginalProb` above its `pm:prob`; its proof then lists itself and the other alternatives. Annotations of one fact
in forms A and B, and equal annotations repeated, give one identifier. `provenance/metadata.jsonl` keeps the original
annotation statements.

`_:export` records the numbers of facts, asserted facts and proofs, the contradiction triple, the probability of
consistency (`pm:consistencyProb`), and whether conditioning is defined. The proof list of the contradiction and those
of the answers give joint and conditional probabilities from the original event probabilities.

The same file can be written from an existing engine:

```java
MaterializedTurtle.write(plans, originalInput, engine, Path.of("materialized.ttl"));
```

with the plans and the annotated input from which the engine was built.
