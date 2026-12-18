# Experiments

Scripts that rebuild the inputs of the evaluation from public data and run the two main experiments:

- **Cost** (Section 4.2): CPU time of ProbMat against forward chaining in unmodified Jena and against the max and
  noisy-or combination rules, on the GO graphs of ten species and on LUBM with 1, 2, 5 and 10 universities.
- **Table 1** (Section 4.3): the mean absolute error of max, path noisy-or and support noisy-or relative to the exact
  marginals of the inferred GO annotations.

| Directory | Contents |
| --- | --- |
| `go/` | `fetch.py` downloads the GO releases, `prepare.py` builds the engine inputs, the exact marginals and the errors of the combination rules, `table1.py` prints Table 1, `check.py` compares the marginals of ProbMat with the exact ones |
| `lubm/` | `prepare.py` downloads the UBA 1.7 generator and `univ-bench.owl`, generates the data and assigns the probabilities |
| `cost/` | `run_one.sh` runs one timed JVM, `run_batch.py` runs all of them, `summarize.py` reports the medians and ratios |

## Requirements

Linux with GNU `time` (`/usr/bin/time`) and `taskset`, JDK 17, Maven 3, and Python 3.9 or later. The GO scripts use
the Python standard library only; the LUBM script needs `rdflib` (`pip install rdflib==7.6.0`). The cost comparison runs
every JVM with a 40 GiB heap.

## 1. Build

From the repository root:

```sh
mvn -pl jena-probmat package dependency:copy-dependencies -DskipTests -Drat.skip=true -DincludeScope=runtime
```

The scripts below run from `jena-probmat/experiments/`, and `WORK` is any directory for the data and results:

```sh
cd jena-probmat/experiments
WORK=/path/to/work
```

## 2. GO

GO inputs come from the GO releases of 1 January 2014 and 1 January 2017: `go-basic.obo` and the annotation files of
ten species (`sgd`, `dictybase`, `tair`, `pombase`, `fb`, `wb`, `zfin`, `mgi`, `goa_human`, `goa_chicken`).
`fetch.py` downloads the 22 files from `release.geneontology.org` and checks their sha256.

```sh
python3 go/fetch.py --data $WORK/go-data
python3 go/prepare.py --data $WORK/go-data --output $WORK/go
python3 go/table1.py $WORK/go
```

`prepare.py` estimates the probability of every uncertain triple of 2017 from the retention of its stratum between
2014 and 2017 over the ten species, scaled to the period from 2017 to 2020 (appendix on the GO data). For each
species it writes
`$WORK/go/<species>/`:

| File | Contents |
| --- | --- |
| `engine/` | the engine input: `tbox.ttl`, `abox.ttl`, `events.jsonl` and `input.json` |
| `exact.tsv` | the exact marginal of every inferred annotation, computed in closed form without the engine |
| `errors.json` | per category of annotations, their number and the mean absolute error of each combination rule |
| `rates.json` | the rate of every stratum the species uses, and the level of pooling it comes from |

`table1.py` prints Table 1: the number of annotations summed over the species and, for every rule, the median over
the species of the mean absolute error in percentage points.

`check.py` compares the marginals that ProbMat computes for one species with `exact.tsv` and `events.jsonl`:

```sh
CP="$PWD/../target/classes:$PWD/../target/dependency/*"
java -cp "$CP" org.probmat.planner.PlanGenerator $WORK/go/pombase/engine/tbox.ttl $WORK/go-plans
java -Xmx40g -cp "$CP" org.probmat.dataset.ValuesRun $WORK/go/pombase/engine $WORK/go-plans $WORK/check-pombase plans B
python3 go/check.py $WORK/go/pombase $WORK/check-pombase/values.jsonl
```

## 3. LUBM

```sh
for n in 1 2 5 10; do
    python3 lubm/prepare.py --upstream $WORK/lubm-upstream --universities $n --output $WORK/lubm/$n
done
```

`prepare.py` downloads `uba1.7.zip` and `univ-bench.owl` into `--upstream` and checks their sha256, runs the
generator with seed 42, and writes the engine input to `$WORK/lubm/<n>/input/`. The TBox is the OWL 2 RL part of
`univ-bench.owl`; `rl-approximation.json` lists the axioms it leaves out. Every generated triple is uncertain, with a
probability in (0, 1] taken from the sha256 of the triple.

## 4. Cost

```sh
python3 cost/run_batch.py --results $WORK/cost --cpus 2,3,4,5 --go $WORK/go \
    --lubm $WORK/lubm/1/input $WORK/lubm/2/input $WORK/lubm/5/input $WORK/lubm/10/input
python3 cost/summarize.py $WORK/cost
```

`run_batch.py` first constructs the plans of every distinct TBox three times (`PlanGenerator`), then runs every
workload in four rows, three times each, with the order of the rows rotated:

| Row | Command |
| --- | --- |
| `stock` | `CombinationRun INPUT PLANS OUT B stock`: forward chaining in unmodified Jena |
| `max` | `CombinationRun INPUT PLANS OUT B max` with `-Dcombination.values=true` |
| `noisy-or` | `CombinationRun INPUT PLANS OUT B noisy-or` with `-Dcombination.values=true` |
| `probmat` | `ValuesRun INPUT PLANS OUT plans B`: the marginal of every materialized triple |

Every run is a fresh JVM with `-Xmx40g -XX:ActiveProcessorCount=2`, pinned with `taskset` to one CPU of `--cpus`,
one run per CPU at a time. On LUBM all rows also get `-Dprobmat.recordMaxProofs=50000000
-Dprobmat.closureProofMaxWork=50000000`. ProbMat uses the default engine settings. Use CPUs that no other process
uses during the batch. A second call with the same `--results` runs only the jobs that have no directory yet.

`summarize.py` takes the CPU time of a run as user plus system seconds of GNU `time`, and the median over the three
repetitions. The time of ProbMat includes the median time of constructing the plans of its TBox: once for the ten
GO graphs, which share one TBox, and once for each LUBM scale. The line `go (10 graphs)` sums the ten GO graphs.
