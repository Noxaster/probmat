# ProbMat

ProbMat computes the marginal probability of every asserted and inferred triple of a probabilistic knowledge graph
during OWL 2 RL forward chaining in Apache Jena 5.5.0. Uncertain triples are independent events, and a triple holds in
a possible world when the rules derive it from the triples of that world. ProbMat also computes the probability of a
triple conditioned on the consistency of the graph and the joint probability of several triples.

This repository is Apache Jena 5.5.0 with one added module, [`jena-probmat`](jena-probmat). The module builds against
the official Jena 5.5.0 artifacts; all other files are those of the Jena 5.5.0 release.

The ontology is compiled once into one evaluation plan per class and property:

| Plan | Relations | Evaluation |
| --- | --- | --- |
| aggregate (`safe` in the code) | finite rewriting without shared uncertain assertions | a SPARQL aggregate over the annotations, evaluated in ARQ or directly in Java |
| guarded | finite rewriting whose answers may share assertions | the aggregate for the individuals that pass the data guard, lineage for the others |
| closure | transitive properties | reachability probabilities over the graph of the property, reused across pairs |
| lineage | all other relations | the derivations recorded during forward chaining, evaluated as a DNF |

Plans need no data. The engine then materializes the graph with Jena's forward RETE engine, records the rule firings
that the plans require, and evaluates the plan of every relation.

## Build and test

Requirements: JDK 17, Maven 3, and Python 3 with `rdflib` and `numpy` for the test fixtures. From the repository root:

```sh
mvn -pl jena-probmat package dependency:copy-dependencies -DskipTests -Drat.skip=true -DincludeScope=runtime
```

The tests use a synthetic dataset whose instances are small enough to enumerate all possible worlds
([jena-probmat/tools/small-dataset](jena-probmat/tools/small-dataset/README.md)). Generate it once, then run the
Python and Java tests:

```sh
python3 jena-probmat/tools/small-dataset/install_fixtures.py
python3 jena-probmat/tools/test_tbox_translation.py
python3 jena-probmat/tools/plangen/test_plangen.py
mvn -pl jena-probmat test -Dtest='org/probmat/**/Test*' -Dsurefire.failIfNoSpecifiedTests=false -Drat.skip=true
```

## Quick start

The example in [jena-probmat/examples/query](jena-probmat/examples/query) has two classes below `Person` and one
individual:

```turtle
:Student rdfs:subClassOf :Person .
:Scholar rdfs:subClassOf :Person .

:alice a :Student, :Scholar .
:student-source rdf:reifies <<( :alice a :Student )>> ; pm:prob 0.5 .
:scholar-source rdf:reifies <<( :alice a :Scholar )>> ; pm:prob 0.4 .
```

On Linux, from the repository root (use `;` between classpath entries on Windows):

```sh
CP='jena-probmat/target/classes:jena-probmat/target/dependency/*'
java -cp "$CP" org.probmat.planner.PlanGenerator jena-probmat/examples/query/tbox.ttl /tmp/student-plans
java -cp "$CP" org.probmat.dataset.ValuesRun jena-probmat/examples/query /tmp/student-plans /tmp/student-values plans A
```

`/tmp/student-values/values.jsonl` holds one line per materialized triple. `Person(alice)` has probability
1 - 0.5 × 0.6 = 0.7:

```json
{"fact": "<http://ex.org/o#alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/o#Person> .", "pr": 0.7}
```

The same materialization answers SPARQL queries with the probability that each answer exists:

```sh
java -cp "$CP" org.probmat.query.QueryCli create /tmp/student-plans jena-probmat/examples/query/abox.ttl /tmp/student-snapshot
java -cp "$CP" org.probmat.query.QueryCli query /tmp/student-snapshot jena-probmat/examples/query/query.rq
```

The query asks for the students who are persons and reads the annotation of `Student(alice)`. Its answer binds `x`
to `alice` and `p` to 0.5, with `pr = 0.5`. Both triples of the answer depend on the same event, which the product of
their marginals, 0.35, ignores.

## Input

**TBox.** An OWL 2 RL ontology in any RDF syntax that Jena reads (Turtle when the extension is unknown).
`PlanGenerator` also translates `owl:hasSelf`, `owl:ReflexiveProperty`, the top and bottom properties, and datatype
ranges over the datatypes that Jena knows. `--imports catalog.json` maps imported ontology IRIs to files.

**ABox.** The asserted triples, and for each uncertain triple an annotation with property `pm:prob`
(`http://ex.org/probmat#prob`) and a probability in (0, 1]. A triple without an annotation is certain. Two forms
have the same meaning:

- **A, reifier:** `:r rdf:reifies <<( s p o )>> ; pm:prob 0.5 .` (Turtle 1.2, as in the example above).
  Jena reads `<< s p o >> pm:prob 0.5` in the same way.
- **B, triple term:** the triple term itself is the subject of `pm:prob`, built through the Jena API
  (`NodeFactory.createTripleTerm`), or one JSON line per uncertain triple in `events.jsonl`:
  `{"terms": ["<s>", "<p>", "<o>"], "probability": 0.5}`.

Equal annotations of one triple, in either form, are one event. The command-line entry points read an input
directory with `abox.ttl` (form A) or `events.jsonl` (form B); `DatasetCheck` also reads `abox.nt`, the plain triples.

## Command-line entry points

Every entry point writes to a new output directory and reads a plan directory written by `PlanGenerator`.

| Class | Arguments | Output |
| --- | --- | --- |
| `org.probmat.planner.PlanGenerator` | `<tbox> <plans> [--imports catalog.json]` | the TBox, `rules.jena`, `rules.json`, `plans.json`, and the query of every aggregate and guarded plan |
| `org.probmat.dataset.ValuesRun` | `<input> <plans> <output> <plans\|lineage> <A\|B>` | `values.jsonl` with the marginal of every materialized triple, and `result.json` |
| `org.probmat.dataset.BenchmarkRun` | `<input> <plans> <output> <plans\|lineage\|counter> <max-facts> <all\|uncertain> <A\|B>` | marginals and conditional probabilities of a selection of triples, the provenance bundle and `materialized.ttl` |
| `org.probmat.dataset.FullRun` | `<input> <plans> <A\|B> inventory <output>` | `targets.jsonl` with every materialized triple, and the provenance bundle |
| | `<input> <plans> <A\|B> worker <seconds>` | reads lines of `targets.jsonl` from standard input and writes one answer per triple, each within the time limit |
| `org.probmat.controls.CombinationRun` | `<input> <plans> <output> <A\|B> <stock\|plain\|record\|max\|noisy-or>` | forward chaining without probabilities, or scores by a combination rule, and `result.json` |
| `org.probmat.dataset.DatasetCheck` | `<input> <report.json> [<plans> <max-facts>]` | checks that forms A and B of an input describe the same events, and compares their results |
| `org.probmat.query.QueryCli` | `create <plans> <abox.ttl> <snapshot>`, `query <snapshot> <query.rq>` | a replay snapshot, and the answers of a query with `pr` and `pr_given_cons` |

`plans` evaluates each relation with its plan, `lineage` evaluates every relation from its recorded derivations, and
`counter` passes every lineage to the external model counter. `result.json` gives the seconds of each phase, the
counts of materialized triples and computed values, and the status.

## Comparing with forward chaining and combination rules

`CombinationRun` runs the alternatives on the same input directory and the same `rules.jena` as ProbMat:

- `stock`: forward chaining in unmodified Jena, a `GenericRuleReasoner` in `FORWARD_RETE` mode with every rule.
- `max` and `noisy-or`: the materialization of ProbMat with every rule firing recorded, then one score per triple,
  propagated along the derivations to a fixpoint. With `-Dcombination.values=true` the scores are written to
  `values.jsonl`, one line per triple in the order that `ValuesRun` uses.

`PlanGenerator` runs once per ontology, and its `rules.jena` serves all four configurations. Run every configuration
in a fresh JVM with the same JVM options on the same pinned core, and take the CPU time of the process:

```sh
J="java -Xmx40g -cp $CP"
for i in 1 2 3; do
  taskset -c 0 /usr/bin/time -v $J org.probmat.dataset.ValuesRun in plans out/probmat-$i plans B
  taskset -c 0 /usr/bin/time -v $J org.probmat.controls.CombinationRun in plans out/jena-$i B stock
  taskset -c 0 /usr/bin/time -v $J -Dcombination.values=true org.probmat.controls.CombinationRun in plans out/max-$i B max
  taskset -c 0 /usr/bin/time -v $J -Dcombination.values=true org.probmat.controls.CombinationRun in plans out/noisy-or-$i B noisy-or
done
```

## Experiments

[jena-probmat/experiments](jena-probmat/experiments/README.md) rebuilds the GO and LUBM inputs of the evaluation from
public data, runs the cost comparison and computes the errors of the combination rules.

## Output

**Marginals.** `values.jsonl` of `ValuesRun` has one line `{"fact": "<s> <p> <o> .", "pr": v}` per materialized
triple, in the order of the N-Triples text. Its `result.json` has the status `complete` when every value was
computed.

**Provenance bundle.** `BenchmarkRun` and `FullRun inventory` write `provenance/`:

| File | Contents |
| --- | --- |
| `events.jsonl` | the asserted events and their probabilities |
| `metadata.jsonl` | the annotation statements of the input |
| `materialized.jsonl` | all materialized triples |
| `dictionary.jsonl` | integer ids of the triples in the recorded derivations |
| `derivations.jsonl` | the recorded rule firings: head id, rule id and body ids |
| `rules.jsonl` | the rules of those firings |
| `plans/` | the TBox, rules and plans |
| `snapshot.json` | format version, counts and file checksums |

A firing `{"head": 8, "rule": 2, "body": [3, 5]}` says that rule 2 derived triple 8 from triples 3 and 5; several
firings of one head are alternative proofs. `ProvenanceBundle.read(path)` checks the bundle and rebuilds the engine,
and `lineage(fact)` returns the DNF of a triple over the original events.

**Turtle.** `materialized.ttl` of `BenchmarkRun` gives every materialized triple with its marginal, its conditional
probability and its proofs as lists of asserted triples ([format](jena-probmat/examples/query/README.md)).

## Queries

`MaterializedQuery` and `QueryCli query` compute, for each answer of a SELECT query, the probability that the answer
exists, and for an ASK query the probability that it is true. They conjoin the lineages of the matched triples for
joins and disjoin them for alternative matches, so an event shared by several triples counts once. Queries use basic
graph patterns, joins, `UNION`, projection, `DISTINCT`, `ASK`, and filters on term equality, comparisons, Boolean
operators, `BOUND` and node types. The default graph holds the materialized triples; the graph
`<urn:probmat:metadata>` holds the annotation statements of the input.

## Configuration

System properties, set with `-D`:

| Property | Default | Effect |
| --- | --- | --- |
| `probmat.execution` | `plans` | `lineage` evaluates every relation from its recorded derivations |
| `probmat.closureModule` | on | `off` evaluates transitive properties from their recorded derivations |
| `probmat.planEval` | `direct` | `sparql` runs the SPARQL query of each aggregate plan in ARQ instead of evaluating it in Java |
| `probmat.guardEval` | `index` | evaluator of the data guards: `index`, `auto` (no indexes) or `sparql` |
| `probmat.guardedLineage` | `rewriting` | `recorded` takes the lineage of flagged answers from the recorded derivations |
| `probmat.lineageMaxWork` | 1,000,000 | candidate terms per lineage expansion |
| `probmat.lineageMaxBytes` | 64 MiB | memory per lineage expansion, at most one eighth of the heap |
| `probmat.recordMaxProofs` | 2,000,000 | recorded proofs per materialization |
| `probmat.readOnceMaxVariables` | 2,048 | variables of the read-once test |
| `probmat.epsilon` | 0.01 | absolute error of an estimate |
| `probmat.dnfBoundBudget`, `probmat.dnfBoundBudgetMax` | 100,000, 1,600,000 | Shannon expansion steps for the bounds of a DNF |
| `probmat.factoringNodes`, `probmat.factoringSeconds`, `probmat.factoringTotalSeconds` | 20,000, 10, 600 | factoring of the reliability networks of closure plans |
| `probmat.counter` | `none` | path of the model counter, also `PROBMAT_COUNTER`; `none` keeps every evaluation in Java |
| `probmat.counterSeconds`, `probmat.counterTotalSeconds` | 10, 600 | seconds per counter call and per JVM |
| `probmat.counterProcesses`, `probmat.counterMemoryMb` | 2, 8,000 | parallel counter processes and their memory |

`direct` and `rewriting` read the lifted plan files that `PlanGenerator` writes; for a plan bundle without them the
defaults are `sparql` and `recorded`. A triple whose evaluation reaches the limits gets an estimate: an absolute
ε-approximation or sound bounds.

## External model counter

d4 performs weighted projected model counting of lineages. On Linux x86_64, with `g++`, `cmake`, `make`,
`ninja-build`, `git`, `patch`, `curl`, `libgmp-dev`, `zlib1g-dev` and `libboost-program-options-dev` installed, run:

```sh
sh jena-probmat/tools/counters/build.sh /path/to/new/counters
```

The script builds d4v2 at revision `15eff31962466804a48374826b9e5a746fc2766e` with a patch for its weight scan,
checks the hashes of both downloads, and writes `bin/d4`. Set `-Dprobmat.counter=/path/to/new/counters/bin/d4`. The
counter tests run with:

```sh
mvn -q -pl jena-probmat -Drat.skip=true '-Dtest=org/probmat/prob/Test*,org/probmat/closure/TestCoreBackend' \
  '-DargLine=-Dprobmat.counter=/path/to/bin/d4 -Dprobmat.counterSeconds=120' test
```

## Code layout

```
jena-probmat/
  src/main/java/org/probmat/
    planner/   TBox translation, rewriting and plan generation (PlanGenerator)
    plan/      plan bundles, aggregate and guarded plans, data guards
    engine/    ProbMatEngine: materialization, evaluation of every relation by its plan, conditioning
    rete/      RecordingInfGraph and IndexedReteEngine: forward RETE that reports every rule firing
    lineage/   recorded derivations and their DNFs
    closure/   closure plans: transitive materialization, reachability, bounds
    prob/      exact evaluation, read-once formulas, estimates, the external counter
    query/     queries over the materialization and replay snapshots
    io/        annotated input, plan and provenance bundles, Turtle output
    dataset/   command-line entry points for runs over a dataset
    controls/  CombinationRun and the combination rules
  src/test/java/org/probmat/   tests of every package
  examples/    the input of the quick start
  experiments/ data preparation and runs of the evaluation
  tools/
    small-dataset/  generator of the synthetic test dataset with exact reference answers
    plangen/        Python reference planner, a test oracle
    counters/       build script of the d4 model counter
```

## License

Apache License 2.0, as Apache Jena. The build script of the model counter downloads PaToH, which its authors
license for non-commercial research use.

## Apache Jena

Welcome to Apache Jena, a Java framework for writing Semantic Web applications.

See https://jena.apache.org/ for the project website, including documentation.

The codebase for the active modules is in git:

https://github.com/apache/jena
