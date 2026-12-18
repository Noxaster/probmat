# ProbMat plan generator

The default Java entry is `org.probmat.planner.PlanGenerator`; see the
[README of the repository](../../../README.md) for its invocation and coverage. `plangen.py` is retained as the independent reference implementation.

`plangen.py` compiles an ontology into one plan per relation and writes the SPARQL queries of the safe and guarded
plans, which `org.probmat.plan.SafePlans` runs in ARQ. The module docstring describes the lifted plan construction.

```
python3 tools/plangen/plangen.py src/test/resources/probmat-small target/python-reference-plans --check
```

- Input: a directory with one subdirectory per family, each holding a required `tbox.ttl`. Rules are derived from
  that TBox; any input `rules.json` is ignored. Unsupported or partly translated axioms cause an error.
- Output: per family, paired `rules.json`, `rules.jena`, `plans.json` and, per safe or guarded relation, its query `<relation>.rq` and
  `<relation>.plan.json` with the lifted plan as a tree (for the answers (a, a) of a binary relation as well) and
  the minimized rewriting, which `org.probmat.plan.LiftedPlans` evaluates directly and
  `org.probmat.plan.RewritingLineage` matches. `plans.json` lists the relations to record for the plans
  (`record_plans`), for the plans when guarded relations take their lineage from the rewriting
  (`record_plans_lazy_guarded`), and for the conditioning as well (`record`).
  Load the generated `rules.jena` with these plans: bottom-rule indices refer to its order.
- `--check` evaluates every plan in Python on every instance and compares with `truth.json`; guarded facts of
  individuals that violate their guard are skipped, since their plan is a lineage plan. A mismatch makes the command
  exit with a nonzero status after checking all families. The `build_family(..., check=True)` API raises
  `PlanCheckError` when its family has mismatches.
- Dependencies: `probmat_tbox_lib.py` and `plangen_lib.py` in `jena-probmat/tools/`, found through the environment
  variable `PROBMAT_TOOLS` (default: the parent directory of this script), plus rdflib.

## Caps

The OWL translator preserves `owl:Nothing` and anonymous disjoint-class members, and supports property chains
beyond nine edges. Unsupported datatype class restrictions raise `UnsupportedDatatypeError`, including nested
restrictions, instead of generating rules with missing conditions.

Rules with fixed constants do not have a complete parameterized rewriting. Relations depending on them use lineage
plans, except for transitive properties handled by the closure module. If bottom depends on a constant rule, its
dependencies form one coarse group; no relation is marked globally unsatisfiable from that partial rewriting.
Projection filters use `sameTerm`, so distinct RDF terms are kept separate even when their literal values are equal.

Every unfolding of a rewriting (`probmat_tbox_lib.Unfolder.unfold_query`) is capped by `CAPS`: 40 rounds, 300 CQs,
CQs of at most 5 atoms, and 2,000,000 steps. A step is an expansion, a homomorphism test, or a candidate atom tried
inside a test, and the steps are checked at every test, inside a round too. The levels and plans therefore do not
depend on the machine or its load.

- A rewriting whose CQs all have one atom has no cap: it has finitely many CQs (one per relation and pattern of
  terms), so it always ends. Such a relation is L0, and its safe plan is the independent union of its atoms,
  however many there are.
- Unbounded rewritings stop at 300 CQs or at 2,000,000 steps.
- Minimization tests a CQ only against the CQs whose relations all occur in it, since only those can map into it.
  The result is the same as testing all pairs.
- A relation whose unfolding hits a cap although it has no recursion (level L1-undetermined) gets a lineage plan
  with a `fallback` note.

## Groups of bottom

The groups keep their definition: the components of the CQs of the rewriting Q of bottom, linked by shared
relations. A group is safe when `ucq_safety` finds its CQs hierarchical and without inversion, and it holds the
bottom rules whose body has one of its relations. `bottom_groups` computes them without enumerating Q (its
docstring gives the argument):

- `BottomChase` decides whether a CQ entails bottom by forward chaining on the CQ. This is what the homomorphisms
  from Q decide. It gives `touched_groups`, and the killed relations, whose single atom entails bottom. Such an atom
  is a CQ of Q and forms a group of its own.
- A disjointness rule A ⊓ B ⊑ ⊥ whose classes have bounded rewritings of single atoms (nodes of the signed derivation
  graph) links all relations of both rewritings that are not killed. This takes |W_A| + |W_B| steps instead of
  |W_A| · |W_B| CQs.
- Every other bottom rule, and every killed relation, is unfolded on its own (`BOTTOM_CAPS`: 20,000,000 steps per
  rule, 200,000,000 in all). A new CQ is dropped when a CQ known to be in Q maps into it.

A bottom rule whose rewriting does not end within the caps is coarsened. The relations it depends on form one
group, marked unsafe and `"coarse": true`, and `plans.json` gets `bottom_groups` with the reason. A bottom rule
whose body meets several groups is handled the same way. Coarsening
only merges groups and makes them unsafe, so the conditioning on bottom stays exact.

The touched groups come from the CQs of a relation's rewriting that do not entail bottom. Dropping the others leaves
Pr(f ∧ cons) unchanged, but then Pr(f | cons) is the probability of the remaining CQs, not Pr(f). Two keys of a
relation in `plans.json` cover the cases where this matters:

- `"unsatisfiable": true`: the relation is killed, so every CQ entails bottom and Pr(f | cons) = 0.
- `"condition_on_lineage": true`: some CQs entail bottom (`bottom_cqs` counts them), or, without a finite
  rewriting, the relation depends on a killed relation. This flag is needed even when a touched group has bottom
  rules: that group may have no matches in the current ABox while a dropped proof still causes a conflict elsewhere.
  The engine checks for actual conflicts and conditions on the fact's lineage when needed, and the relation is
  recorded. The family `unsatisfiable` covers this with `Venue`: its Stadium/Closed group is empty, but the proof
  through Library must still be removed by conditioning.

## Tests

`python3 tools/plangen/test_plangen.py` checks
- the guards: one link and one inverted property give the violators query of one pattern, several give the UNION of one
  pattern per pair of links and inverted property, and on random instances the guarded plan equals the enumeration
  of the possible worlds for every individual outside the violators; the answer driver of a query occurs once;
- the caps: 400 subclasses give a safe plan of 401 atoms, an unbounded rewriting stops with the same result on every
  run, and the indexed minimization equals the minimization over all pairs;
- the groups of bottom: on hand-made and random TBoxes, `bottom_groups` and `BottomChase` give what the complete
  unfolding of Q gives wherever it ends, and an unbounded rewriting gives a coarse group that holds the relations of
  every CQ the complete unfolding finds up to depth 6.
