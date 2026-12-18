# ProbMat small synthetic dataset

Synthetic instances that are small enough to enumerate every possible world, so that every fact has an exact
reference answer. The dataset covers every kind of reasoning in ProbMat: safe, guarded, lineage and closure plans,
and conditioning on consistency. It serves as acceptance data for the Jena implementation.

The repository contains only the scripts. Generate the data locally.

## Usage

| Command | What it does |
| --- | --- |
| `python3 install_fixtures.py` | Builds the Java planner and `data/`, copies the data to `src/test/resources/probmat-small/`, and generates paired rules and plans with Java into `src/test/resources/probmat-small-plans/`. The tests of `jena-probmat` read both |
| `sh install-fixtures.sh` | Calls the same installer; accepts the same arguments |
| `python3 install_fixtures.py --planner python --resources /path/to/reference-fixtures` | Generates a separate set of disposable fixtures with the Python reference planner |
| `python3 build.py` | Rebuilds `data/` and runs the checks listed below |
| `python3 test_dataset.py` | Checks probability export and random input validation |
| `python3 check_bruteforce.py` | Independent check: materializes every world of every instance and compares with `truth.json` |
| `sh check/run.sh` | Tests rejection of invalid probabilities, then checks the dataset against stock Jena 5.5.0: rule and ABox parsing, probabilities, and FORWARD_RETE materialization |

- Python dependencies: rdflib and numpy, plus `../probmat_tbox_lib.py`, `../plangen_lib.py` and `../readonce_lib.py`.
- Default plan generation also requires a Java 17+ JDK and Maven. On Windows use `python` instead of `python3`.
- The installer stages all fixtures before replacing the three generated fixture directories.
- Python generates the synthetic facts, independent expected answers and five rule-only regression fixtures.
  Java generates the ten families and five TBox-based regression bundles. The default engine tests load the
  paired rules from the Java plan directory, not the oracle's rules in `data/`.
- `check/run.sh` resolves the official 5.5.0 jars with `mvn dependency:build-classpath`.

## Content

- 10 families, one TBox each, and 74 instances with 1,465 facts in their materializations, not counting ⊥.
- Every instance has at most 15 uncertain facts, that is, at most 32,768 possible worlds.

| Family | Coverage |
| --- | --- |
| running | A chain of length 2 under an existential and a disjointness, and a reduction instance from bipartite 2-DNF |
| safe | Single-atom rewritings, a chain of length 2, star-shaped CQs, a shared separator, ∀ on the right; edge cases with self-loops, asserted facts that are also derived, and certain facts |
| guarded | Three kinds of inversion; guards that hold and guards that fail; an H1 embedding; an inverted self-loop |
| nesting | ∃R.(∃S.C), a chain of length 3, a chain-defined property under ∃, on H0-shaped and tree-shaped data |
| recursion | ∃R.A ⊑ A, A ⊑ ∀R.A, a chain through its own head, on data with cycles and self-loops |
| closure | Undirected and directed transitive properties: Wheatstone bridge, series-parallel graph, cut vertex, directed bridge, (x, x) pairs, edges derived through a subproperty |
| conditioning | Six safe groups and one unsafe H1-shaped group; consistent ABoxes, Pr(cons) = 0, an instance whose lineage of ⊥ is that of H1 |
| mixed | All four plans in one TBox, with a safe and an unsafe group |
| unsatisfiable | An unsatisfiable class (Library ⊑ Building ⊓ Organisation, which are disjoint) and a property whose domain is it: their facts have Pr(· \| cons) = 0; Building and Venue have a proof through Library, and Venue touches a Stadium/Closed group with no matches, so conditioning must still drop the Library proof |
| reach | Class memberships as in Wikidata (stated ⊑ memberOf, stated ∘ up ⊑ memberOf, up transitive): one type edge, two type edges meeting at a cut vertex, a Wheatstone bridge through the new source, an entity that is also a class, subclass cycles, asserted and certain memberships, certain subclass edges, and punnedType, a type edge that is also a subclass edge, so that the events are dependent and the memberships take their lineage |

## Files

```
families.py           TBoxes in a small description language, hand-written ABoxes, random ABox specs,
                      expected plans and groups
oracle.py             reference program: materialization, truth tables, exact probabilities, two independent
                      lineage computations, read-once test
build.py              output and checks
check_bruteforce.py   world-by-world check
check/                check against stock Jena 5.5.0
data/                 generated, not in the repository:
  manifest.json, coverage.json
  <family>/           tbox.ttl  rules.jena  rules.json  family.json
  <family>/<instance>/   abox.ttl  facts.tsv  materialization.nt  truth.json
```

## Conventions

Input probabilities must be in `(0, 1]`. The oracle uses the original exact fractions; RDF output uses decimal
literals rounded to double precision. Generation rejects positive probabilities that round to zero and uncertain
probabilities that round to one, before writing the instance. Other values keep the usual double approximation.

Random specifications use nonnegative integer count ranges. Every combination of the requested certain and
uncertain counts must fit the pool of unique candidate facts.
Repeated schema entries or pool values do not create duplicate facts.

- Individuals, classes and properties live in `http://ex.org/o#`. The probability predicate is
  `http://ex.org/probmat#prob`. ⊥ is the triple `ex:_bot ex:_bot ex:_bot`.
- `abox.ttl` asserts every fact and annotates it with `<< s p o >> pm:prob v .`. Jena 5.5 reads the annotation as an
  RDF 1.2 reifier (`_:r rdf:reifies <<( s p o )>>`). A fact with probability 1 is certain.
- `truth.json` lists, for every fact of the materialization: `pr`, `pr_cond` (null when Pr(cons) = 0) and
  `pr_or_bot` as exact fractions with floats; `lineage` (minimal DNF over all asserted facts) and `lineage_uncertain`
  (without certain facts, which determines the probability); `read_once`; the plan and the conditioning class of the
  fact's relation; and `guard_holds` for guarded relations.
- `family.json` gives, for every relation, the plan, the classifier level, whether the rewriting is finite, the groups
  it touches and its conditioning class; the groups of ⊥ with their CQs; and the SPARQL of every guard.

## How the data is checked

1. `families.py` translates each TBox into rules, and `probmat_tbox_lib.from_owl` translates `tbox.ttl` again,
   independently. The two rule sets agree rule by rule.
2. The classifier's levels, mapped to plans, equal the expected plans.
3. The groups of ⊥ and their safety equal the expected ones.
4. The reference program checks itself: truth tables against world-by-world materialization on sampled worlds; two
   lineage computations against each other; read-once evaluation against enumeration; the rescaling equation for
   every fact.
5. Values computed by hand are checked one by one.
6. `check_bruteforce.py` and `check/run.sh` repeat the comparison by full enumeration and with stock Jena.
