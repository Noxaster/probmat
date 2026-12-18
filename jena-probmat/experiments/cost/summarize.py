#!/usr/bin/env python3
"""CPU time of the cost comparison of run_batch.py: medians per workload and row, and ratios between the rows.

CPU time is user plus system seconds from GNU time. Only runs with status ok count. For every workload and row it
takes the median over the repetitions; ProbMat also gets the median plan construction time of its TBox. A group of
workloads (the GO graphs) is also summed, with the plan construction of each TBox counted once.

Columns: materialized triples (lines of values.jsonl of ProbMat), median CPU seconds of stock (Jena forward
chaining), max, noisy-or, ProbMat and plan construction, ProbMat with plan construction, and the ratios of ProbMat
with plan construction, max and noisy-or to stock and of ProbMat with plan construction to max and noisy-or.

  python3 summarize.py RESULTS
"""
import argparse
import json
import re
import statistics
import sys
from pathlib import Path

ROWS = ('stock', 'max', 'noisy-or', 'probmat')


def cpu_seconds(run):
    """User plus system seconds of a run with status ok, or None."""
    status = run / 'status.txt'
    if not status.is_file() or status.read_text().strip() != 'ok':
        return None
    text = (run / 'time.txt').read_text()
    user = re.search(r'User time \(seconds\): ([\d.]+)', text)
    system = re.search(r'System time \(seconds\): ([\d.]+)', text)
    return float(user.group(1)) + float(system.group(1))


def medians(directory, problems, name):
    """(median CPU seconds over the repetitions in `directory`, lines of their values.jsonl or None)."""
    reps = sorted(directory.glob('rep-*'))
    seconds = [s for s in (cpu_seconds(rep) for rep in reps) if s is not None]
    if len(seconds) < len(reps) or not reps:
        problems.append('%s: %d of %d runs ok' % (name, len(seconds), len(reps)))
    values = {tuple((rep / 'values.txt').read_text().split()) for rep in reps if (rep / 'values.txt').is_file()}
    if len(values) > 1:
        problems.append('%s: the repetitions wrote different values' % name)
    lines = int(next(iter(values))[1]) if values else None
    return (statistics.median(seconds) if seconds else None), lines


def line(name, triples, m):
    """One line of the table from the medians m = {stock, max, noisy-or, probmat, plans}."""
    def show(x, width, digits):
        return ('%*.' + str(digits) + 'f') % (width, x) if x is not None else '%*s' % (width, '-')

    total = m['probmat'] + m['plans'] if None not in (m['probmat'], m['plans']) else None

    def ratio(a, b):
        return a / b if None not in (a, b) and b > 0 else None

    cells = [show(m[r], 10, 2) for r in ROWS] + [show(m['plans'], 8, 2), show(total, 10, 2)]
    cells += [show(ratio(total, m['stock']), 9, 2), show(ratio(m['max'], m['stock']), 9, 2),
              show(ratio(m['noisy-or'], m['stock']), 9, 2), show(ratio(total, m['max']), 9, 2),
              show(ratio(total, m['noisy-or']), 9, 2)]
    return '%-16s %11s ' % (name, '-' if triples is None else triples) + ' '.join(cells)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('results', type=Path)
    args = parser.parse_args(argv)
    found = json.loads((args.results / 'workloads.json').read_text(encoding='utf-8'))
    problems = []
    plans = {key: medians(args.results / 'plans' / key, problems, 'plans ' + key)[0]
             for key in sorted({w['tbox'] for w in found})}
    print('%-16s %11s ' % ('workload', 'triples') + ' '.join(
        ['%10s' % r for r in ROWS] + ['%8s' % 'plans', '%10s' % 'probmat+pl'] +
        ['%9s' % h for h in ('pm/stock', 'max/stock', 'nor/stock', 'pm/max', 'pm/nor')]))
    groups = {}
    for w in found:
        m, triples = {}, None
        for row in ROWS:
            m[row], lines = medians(args.results / 'runs' / w['name'] / row, problems, w['name'] + ' ' + row)
            if row == 'probmat':
                triples = lines
        m['plans'] = plans[w['tbox']]
        print(line(w['name'], triples, m))
        if w['group']:
            groups.setdefault(w['group'], []).append((w, m, triples))
    for group, members in sorted(groups.items()):
        total = {}
        for row in ROWS:
            parts = [m[row] for _, m, _ in members]
            total[row] = sum(parts) if None not in parts else None
        parts = [plans[key] for key in sorted({w['tbox'] for w, _, _ in members})]
        total['plans'] = sum(parts) if None not in parts else None
        counts = [t for _, _, t in members]
        name = '%s (%d graphs)' % (group, len(members))
        print(line(name, sum(counts) if None not in counts else None, total))
    for problem in problems:
        print('problem: ' + problem)
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
