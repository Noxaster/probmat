#!/usr/bin/env python3
"""Compares the marginals of ProbMat with the closed form of prepare.py for one species.

Reads values.jsonl of ValuesRun on OUTPUT/S/engine and requires that every annotatedTo triple of exact.tsv is there
with the same probability within the tolerance, that ProbMat derives no other annotatedTo triple, and that every
asserted triple of events.jsonl has its input probability. Exits 0 when nothing differs.

  python3 check.py OUTPUT/S VALUES.jsonl
"""
import argparse
import json
import sys
from pathlib import Path

from golib.engine import NS, name_of

ANNOTATED = '<%sannotatedTo>' % NS


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('species_dir', type=Path, help='OUTPUT/<species> of prepare.py')
    parser.add_argument('values', type=Path, help='values.jsonl of ValuesRun')
    parser.add_argument('--tolerance', type=float, default=1e-9)
    args = parser.parse_args(argv)
    expected = {}
    with (args.species_dir / 'exact.tsv').open(encoding='utf-8') as stream:
        for line in stream:
            gene, term, p = line.rstrip('\n').split('\t')
            expected[(gene, term)] = float(p)
    asserted = {}
    with (args.species_dir / 'engine' / 'events.jsonl').open(encoding='utf-8') as stream:
        for line in stream:
            row = json.loads(line)
            asserted['%s %s %s .' % tuple(row['terms'])] = row['probability']
    seen, problems = set(), []
    worst = {'annotated': 0.0, 'asserted': 0.0}
    counts = {'values': 0, 'annotated': 0, 'asserted': 0}

    def compare(kind, fact, value, reference):
        if not isinstance(value, (int, float)):
            problems.append((kind + ' not computed', fact))
            return
        difference = abs(value - reference)
        worst[kind] = max(worst[kind], difference)
        if difference > args.tolerance:
            problems.append((kind + ' differs', fact, value, reference))

    with args.values.open(encoding='utf-8') as stream:
        for line in stream:
            row = json.loads(line)
            statement, value = row['fact'], row.get('pr')
            counts['values'] += 1
            if statement in asserted:
                counts['asserted'] += 1
                compare('asserted', statement, value, asserted[statement])
            s, p, o = statement[:-2].split(' ')
            if p == ANNOTATED:
                fact = (name_of(s)[1], name_of(o)[1])
                counts['annotated'] += 1
                seen.add(fact)
                if fact in expected:
                    compare('annotated', fact, value, expected[fact])
                else:
                    problems.append(('annotated triple not derived by the closed form', fact))
    problems += [('annotated triple missing', fact) for fact in expected if fact not in seen]
    if counts['asserted'] != len(asserted):
        problems.append(('asserted triples missing', len(asserted) - counts['asserted']))
    report = {'counts': counts, 'expected_annotated': len(expected), 'max_abs_difference': worst,
              'tolerance': args.tolerance, 'problems': len(problems), 'examples': [list(map(str, p)) for p in problems[:20]]}
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0 if not problems else 1


if __name__ == '__main__':
    sys.exit(main())
