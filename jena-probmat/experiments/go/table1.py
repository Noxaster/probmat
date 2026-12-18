#!/usr/bin/env python3
"""Table 1: errors of max and noisy-or on the inferred GO annotations, from the errors.json files of prepare.py.

For every category of annotations, the number of annotations summed over the species, and for every rule the median
over the species of the mean absolute error in percentage points.

  python3 table1.py OUTPUT            (OUTPUT/<species>/errors.json for every species)
"""
import argparse
import json
import statistics
from pathlib import Path

from golib.marginals import CATEGORIES, RULES

LABELS = {'one_support_one_path': 'One support, one path', 'one_support_several_paths': 'One support, several paths',
          'disjoint_supports': 'Disjoint supports', 'overlapping_supports': 'Overlapping supports', 'all': 'All'}
HEADER = ('Supports and paths', 'Annotations', 'Max', 'Path noisy-or', 'Support noisy-or')


def table(reports):
    lines = ['%-28s %12s %8s %14s %17s' % HEADER]
    for where in CATEGORIES + ('all',):
        count = sum(r[where]['annotations'] for r in reports)
        errors = [100 * statistics.median(r[where][rule] for r in reports if r[where][rule] is not None)
                  for rule in RULES]
        lines.append('%-28s %12d %8.3f %14.3f %17.3f' % (LABELS[where], count, *errors))
    return lines


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('output', type=Path, help='the output directory of prepare.py')
    args = parser.parse_args(argv)
    paths = sorted(args.output.glob('*/errors.json'))
    if not paths:
        parser.error('no errors.json below %s' % args.output)
    reports = [json.loads(p.read_text(encoding='utf-8')) for p in paths]
    print('species: %s' % ' '.join(r['species'] for r in reports))
    print('\n'.join(table(reports)))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
