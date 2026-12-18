#!/usr/bin/env bash
# One timed run: a fresh JVM pinned to one CPU under GNU time.
#
#   run_one.sh plans    OUT TBOX
#   run_one.sh probmat  OUT INPUT PLANS
#   run_one.sh stock    OUT INPUT PLANS
#   run_one.sh max      OUT INPUT PLANS
#   run_one.sh noisy-or OUT INPUT PLANS
#
#   plans          PlanGenerator TBOX OUT/run
#   probmat        ValuesRun INPUT PLANS OUT/run plans B: the marginal of every materialized triple
#   stock          CombinationRun INPUT PLANS OUT/run B stock: forward chaining in unmodified Jena
#   max, noisy-or  CombinationRun INPUT PLANS OUT/run B max|noisy-or with -Dcombination.values=true
#
# OUT must not exist. GNU time writes OUT/time.txt, the output of the JVM goes to OUT/stdout.txt and OUT/stderr.txt,
# and OUT/status.txt gets "ok" when the JVM exits 0 and OUT/run/result.json (if the entry point writes one) has the
# status complete, otherwise "failed exit <code> status <status>". OUT/run/values.jsonl is replaced by its sha256 and
# line count in OUT/values.txt unless KEEP_VALUES=1. The script exits 0 for ok and 1 otherwise.
#
# Environment (defaults in brackets):
#   JAVA [java]             the java of a JDK 17
#   PROBMAT_CP              the class path [<module>/target/classes:<module>/target/dependency/*]
#   CPU [0]                 the CPU for taskset
#   HEAP [40g]              -Xmx
#   JVM_OPTIONS             further JVM options separated by spaces
#   TIME [/usr/bin/time]    GNU time
#   KEEP_VALUES [0]         1 keeps OUT/run/values.jsonl
set -euo pipefail

usage() { echo "usage: run_one.sh plans OUT TBOX | run_one.sh probmat|stock|max|noisy-or OUT INPUT PLANS" >&2; exit 2; }
[ $# -ge 3 ] || usage
ROW=$1 OUT=$2
MODULE=$(cd "$(dirname "$0")/../.." && pwd)
JAVA=${JAVA:-java}
CP=${PROBMAT_CP:-$MODULE/target/classes:$MODULE/target/dependency/*}
CPU=${CPU:-0}
HEAP=${HEAP:-40g}
TIME=${TIME:-/usr/bin/time}
OPTIONS=()
[ -z "${JVM_OPTIONS:-}" ] || read -r -a OPTIONS <<<"$JVM_OPTIONS"
JVM=("$JAVA" "-Xmx$HEAP" -XX:ActiveProcessorCount=2 ${OPTIONS[@]+"${OPTIONS[@]}"})

case $ROW in
    plans)
        [ $# -eq 3 ] || usage
        COMMAND=("${JVM[@]}" -cp "$CP" org.probmat.planner.PlanGenerator "$3" "$OUT/run") ;;
    probmat)
        [ $# -eq 4 ] || usage
        COMMAND=("${JVM[@]}" -cp "$CP" org.probmat.dataset.ValuesRun "$3" "$4" "$OUT/run" plans B) ;;
    stock)
        [ $# -eq 4 ] || usage
        COMMAND=("${JVM[@]}" -cp "$CP" org.probmat.controls.CombinationRun "$3" "$4" "$OUT/run" B stock) ;;
    max|noisy-or)
        [ $# -eq 4 ] || usage
        COMMAND=("${JVM[@]}" -Dcombination.values=true -cp "$CP" org.probmat.controls.CombinationRun "$3" "$4" \
                 "$OUT/run" B "$ROW") ;;
    *) usage ;;
esac

[ ! -e "$OUT" ] || { echo "$OUT exists" >&2; exit 2; }
mkdir -p "$OUT"
echo "${COMMAND[*]}" >"$OUT/command.txt"
code=0
taskset -c "$CPU" "$TIME" -v -o "$OUT/time.txt" "${COMMAND[@]}" >"$OUT/stdout.txt" 2>"$OUT/stderr.txt" || code=$?

status=none
if [ -f "$OUT/run/result.json" ]; then
    status=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1])).get("status", "none"))' \
        "$OUT/run/result.json" 2>/dev/null || echo unreadable)
fi
if [ -f "$OUT/run/values.jsonl" ]; then
    echo "$(sha256sum <"$OUT/run/values.jsonl" | cut -d' ' -f1) $(wc -l <"$OUT/run/values.jsonl")" >"$OUT/values.txt"
    [ "${KEEP_VALUES:-0}" = 1 ] || rm "$OUT/run/values.jsonl"
fi
if [ "$code" -eq 0 ] && { [ "$status" = complete ] || [ "$status" = none ]; }; then
    echo ok >"$OUT/status.txt"
    exit 0
fi
echo "failed exit $code status $status" >"$OUT/status.txt"
exit 1
