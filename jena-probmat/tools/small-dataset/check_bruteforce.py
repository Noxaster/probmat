#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Independent check of the reference answers in data/: direct world-by-world materialization with
plangen_lib.materialize, without the truth tables of oracle.py
================================================================================================
For every instance: read rules.json and truth.json, enumerate all 2^n worlds, sum Pr(f), Pr(f ∧ cons) and
Pr(cons) exactly, and compare every fact with truth.json. Usage: python3 check_bruteforce.py [--max-n 16]
"""
import argparse, json, os, sys, time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import plangen_lib

BOT = ('Bot', ())


def fact(lst):
    return (lst[0], tuple(lst[1:]))


def check(inst_dir, rules):
    t = json.load(open(os.path.join(inst_dir, 'truth.json')))
    abox = [(fact(a['fact']), F(a['prob'])) for a in t['abox']]
    certain = [f for f, p in abox if p == 1]
    unc = [(f, p) for f, p in abox if p != 1]
    want = {fact(x['fact']): x for x in t['facts']}
    acc = {f: F(0) for f in want}; acc_c = {f: F(0) for f in want}; cons = F(0)
    for w in range(1 << len(unc)):
        world, pw = set(certain), F(1)
        for i, (f, p) in enumerate(unc):
            if (w >> i) & 1: world.add(f); pw *= p
            else: pw *= 1 - p
        m = plangen_lib.materialize(rules, world)
        ok = BOT not in m
        if ok: cons += pw
        for f in m:
            if f == BOT: continue
            if f not in acc: raise SystemExit(f'{inst_dir}: world {w} derives {f}, which truth.json does not list')
            acc[f] += pw
            if ok: acc_c[f] += pw
    assert cons == F(t['pr_cons']), f'{inst_dir}: Pr(cons) {cons} != {t["pr_cons"]}'
    for f, x in want.items():
        assert acc[f] == F(x['pr']), f'{inst_dir}: Pr of {f} is {acc[f]}, not {x["pr"]}'
        if cons > 0:
            assert acc_c[f] / cons == F(x['pr_cond']), f'{inst_dir}: the conditional probability of {f} differs'
        else:
            assert x['pr_cond'] is None
    return len(unc), len(want)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--max-n', type=int, default=16)
    a = ap.parse_args()
    data = os.path.join(HERE, 'data'); t0 = time.time(); n_inst = n_fact = 0
    for m in json.load(open(os.path.join(data, 'manifest.json'))):
        if m['n_uncertain'] > a.max_n: print('skipped', m['path']); continue
        rules = [([(r, tuple(v)) for r, v in x['body']], (x['head'][0], tuple(x['head'][1])))
                 for x in json.load(open(os.path.join(data, m['family'], 'rules.json')))]
        n, k = check(os.path.join(data, m['path']), rules)
        n_inst += 1; n_fact += k
        print(f'{m["path"]:<40} {1 << n:>6} worlds  {k:>3} facts  agree')
    print(f'\nAll {n_fact} facts of {n_inst} instances agree with world-by-world materialization ({time.time() - t0:.0f}s)')


if __name__ == '__main__':
    main()
