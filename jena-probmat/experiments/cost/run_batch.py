#!/usr/bin/env python3
"""Runs the cost comparison: ProbMat, forward chaining in Jena, max and noisy-or on the GO and LUBM inputs.

Workloads: every species directory OUTPUT/<species>/engine of go/prepare.py under --go, and every input directory
of lubm/prepare.py given with --lubm. The runs of a LUBM input get the JVM options of LUBM_OPTIONS.

  1. Plan construction: PlanGenerator on every distinct tbox.ttl, --reps times. The runs use the plans of the
     first repetition.
  2. Runs: every workload x the rows stock, max, noisy-or, probmat x --reps, the order of the rows rotated by
     repetition and workload.

Every job is one call of run_one.sh: a fresh JVM pinned to one CPU of --cpus, one job per CPU at a time. Writes
RESULTS/workloads.json, RESULTS/plans/<tbox>/rep-N/ and RESULTS/runs/<workload>/<row>/rep-N/. A job whose
directory exists is not run again, so a second call completes an interrupted batch. summarize.py reads RESULTS.

  python3 run_batch.py --results RESULTS --cpus 2,3 --go GO_OUTPUT --lubm LUBM1/input LUBM2/input
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import threading
import time
from pathlib import Path

ROWS = ('stock', 'max', 'noisy-or', 'probmat')
LUBM_OPTIONS = '-Dprobmat.recordMaxProofs=50000000 -Dprobmat.closureProofMaxWork=50000000'
RUN_ONE = Path(__file__).resolve().with_name('run_one.sh')


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def workloads(go, lubm):
    found = []
    if go is not None:
        for engine in sorted(go.glob('*/engine')):
            if (engine / 'events.jsonl').is_file():
                found.append({'name': 'go-' + engine.parent.name, 'group': 'go', 'input': str(engine.resolve()),
                              'options': ''})
    for directory in lubm:
        described = json.loads((directory / 'input.json').read_text(encoding='utf-8'))
        found.append({'name': 'lubm-%d' % described['universities'], 'group': None,
                      'input': str(directory.resolve()), 'options': LUBM_OPTIONS})
    for w in found:
        w['tbox'] = sha256(Path(w['input']) / 'tbox.ttl')[:16]
    return found


class Queue:
    """Runs jobs on a pool of CPUs, one job per CPU at a time."""

    def __init__(self, cpus, environment, log):
        self.cpus, self.environment, self.log = cpus, environment, log
        self.lock, self.failed = threading.Lock(), []

    def run(self, jobs):
        pending = [job for job in jobs if not Path(job[1]).exists()]

        def worker(cpu):
            while True:
                with self.lock:
                    if not pending:
                        return
                    row, out, *arguments = pending.pop(0)
                Path(out).parent.mkdir(parents=True, exist_ok=True)
                environment = dict(self.environment, CPU=cpu)
                environment['JVM_OPTIONS'] = arguments.pop() if row != 'plans' else ''
                started = time.time()
                code = subprocess.call(['bash', str(RUN_ONE), row, out] + arguments, env=environment,
                                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                line = '%s cpu %s exit %d wall %.1f s %s' % (time.strftime('%H:%M:%S'), cpu, code,
                                                             time.time() - started, out)
                with self.lock:
                    print(line, flush=True)
                    with open(self.log, 'a', encoding='utf-8') as stream:
                        stream.write(line + '\n')
                    if code != 0:
                        self.failed.append(out)

        threads = [threading.Thread(target=worker, args=(cpu,)) for cpu in self.cpus]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--results', type=Path, required=True)
    parser.add_argument('--cpus', required=True, help='comma-separated CPU ids, one job per CPU at a time')
    parser.add_argument('--go', type=Path, help='the output directory of go/prepare.py')
    parser.add_argument('--lubm', type=Path, nargs='*', default=[], help='input directories of lubm/prepare.py')
    parser.add_argument('--reps', type=int, default=3)
    parser.add_argument('--heap', default='40g')
    parser.add_argument('--java', default='java')
    parser.add_argument('--keep-values', action='store_true', help='keep values.jsonl of every run')
    args = parser.parse_args(argv)
    found = workloads(args.go, args.lubm)
    if not found:
        parser.error('no workloads: give --go or --lubm')
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    described = results / 'workloads.json'
    if described.exists() and json.loads(described.read_text(encoding='utf-8')) != found:
        parser.error('%s describes other workloads' % described)
    described.write_text(json.dumps(found, indent=1) + '\n', encoding='utf-8')
    environment = dict(os.environ, JAVA=args.java, HEAP=args.heap, KEEP_VALUES='1' if args.keep_values else '0')
    queue = Queue(args.cpus.split(','), environment, results / 'batch.log')

    tboxes = {w['tbox']: Path(w['input']) / 'tbox.ttl' for w in found}
    queue.run([('plans', str(results / 'plans' / key / ('rep-%d' % rep)), str(path))
               for rep in range(1, args.reps + 1) for key, path in sorted(tboxes.items())])
    jobs = []
    for rep in range(1, args.reps + 1):
        for index, w in enumerate(found):
            shift = (rep + index) % len(ROWS)
            plans = str(results / 'plans' / w['tbox'] / 'rep-1' / 'run')
            for row in ROWS[shift:] + ROWS[:shift]:
                jobs.append((row, str(results / 'runs' / w['name'] / row / ('rep-%d' % rep)), w['input'], plans,
                             w['options']))
    queue.run(jobs)
    print('%d failed' % len(queue.failed) + ''.join('\n  ' + out for out in queue.failed))
    return 1 if queue.failed else 0


if __name__ == '__main__':
    sys.exit(main())
