# -*- coding: utf-8 -*-
"""
Reference program: exact probabilities, conditional probabilities and lineages of every fact of a small instance
=============================================================================================================
- First materialize the complete ABox. This gives the materialization M and every ground rule instance whose body
  facts lie in M.
- Truth tables: one integer per fact, whose bit w says whether the fact is in the materialization of world w.
  Bit i of w says whether the i-th uncertain fact is present; certain facts are always present. The rule instances
  are iterated with bitwise AND and OR up to the fixpoint, which is, bit by bit, the least fixpoint of every world.
- Probabilities: D is a common multiple of the denominators of all probabilities, so world weights are integers
  and probabilities are exact fractions.
- The lineage is computed in two independent ways, which are checked against each other:
  (1) the minimal true points of the truth table (the minimal DNF of a monotone function, over uncertain facts);
  (2) a symbolic fixpoint of witness sets (Boolean provenance under absorption, over all asserted facts), which
      must equal (1) once the certain facts are removed.
- A sample of worlds is also materialized world by world with plangen_lib.materialize and compared with the
  truth tables bit by bit.
"""
import itertools, os, random, sys
from collections import defaultdict
from fractions import Fraction as F
from math import lcm

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import plangen_lib
import readonce_lib

BOT = 'Bot'


def index(facts):
    by = defaultdict(list)
    for rel, args in facts: by[rel].append(args)
    return by


def matches(body, by):
    def bt(i, env, used):
        if i == len(body):
            yield env, used
            return
        rel, vs = body[i]
        for args in by.get(rel, ()):
            if len(args) != len(vs): continue
            e, ok = dict(env), True
            for v, t in zip(vs, args):
                if e.setdefault(v, t) != t: ok = False; break
            if ok: yield from bt(i + 1, e, used + ((rel, args),))
    yield from bt(0, {}, ())


def materialize(rules, facts):
    M = set(facts)
    while True:
        by, new = index(M), set()
        for body, head in rules:
            for env, _ in matches(body, by):
                h = (head[0], tuple(env[v] for v in head[1]))
                if h not in M: new.add(h)
        if not new: return M
        M |= new


def ground_instances(rules, M):
    by, inst = index(M), set()
    for body, head in rules:
        for env, used in matches(body, by):
            inst.add(((head[0], tuple(env[v] for v in head[1])), tuple(sorted(set(used)))))
    return sorted(inst)


def var_patterns(n):
    N, pats = 1 << n, []
    for i in range(n):
        half = 1 << i
        block = ((1 << half) - 1) << half
        pats.append(block * (((1 << N) - 1) // ((1 << (2 * half)) - 1)))
    return pats


def set_bits(x, n):
    N = 1 << n
    raw = np.frombuffer(x.to_bytes(max(1, N // 8), 'little'), dtype=np.uint8)
    return np.flatnonzero(np.unpackbits(raw, bitorder='little')[:N])


def minimize_sets(sets):
    out = []
    for s in sorted(set(sets), key=lambda s: (len(s), sorted(s))):
        if not any(o <= s for o in out): out.append(s)
    return out


def witnesses(M, instances, asserted_id, cap=50000):
    wit = {f: [] for f in M}
    for f, i in asserted_id.items(): wit[f] = [frozenset([i])]
    changed = True
    while changed:
        changed = False
        for h, body in instances:
            combos = [frozenset()]
            for b in body:
                combos = minimize_sets([c | s for c in combos for s in wit[b]])
                if not combos: break
            if not combos: continue
            new = minimize_sets(wit[h] + combos)
            if set(new) != set(wit[h]):
                if len(new) > cap: raise RuntimeError(f'the witness set of {h} exceeds {cap}')
                wit[h], changed = new, True
    return wit


def solve(rules, abox, sample_worlds=64, seed=0):
    """abox: [(fact, Fraction probability)] with distinct facts. Returns a result dict keyed by fact."""
    facts = [f for f, _ in abox]
    assert len(set(facts)) == len(facts), 'duplicate asserted fact'
    prob = dict(abox)
    ids = {f: f't{k + 1}' for k, f in enumerate(facts)}
    certain = [f for f in facts if prob[f] == 1]
    uncertain = [f for f in facts if prob[f] != 1]
    n = len(uncertain)
    uidx = {f: i for i, f in enumerate(uncertain)}
    D = lcm(*[p.denominator for p in prob.values()]) if prob else 1
    for p in prob.values(): assert 0 < p <= 1 and (p * D).denominator == 1

    M = materialize(rules, facts)
    inst = ground_instances(rules, M)

    N = 1 << n
    ALL = (1 << N) - 1
    pats = var_patterns(n)
    tt = {f: 0 for f in M}
    for f in uncertain: tt[f] = pats[uidx[f]]
    for f in certain: tt[f] = ALL
    changed = True
    while changed:
        changed = False
        for h, body in inst:
            v = ALL
            for b in body:
                v &= tt[b]
                if not v: break
            if v & ~tt[h]:
                tt[h] |= v; changed = True

    W = [1]
    for f in uncertain:
        num = int(prob[f] * D)
        W = [w * (D - num) for w in W] + [w * num for w in W]
    den = D ** n

    def pr(x):
        return F(sum(W[i] for i in set_bits(x, n)), den)

    rng = random.Random(seed)
    worlds = {0, N - 1} | {rng.randrange(N) for _ in range(min(sample_worlds, N))}
    for w in sorted(worlds):
        world = set(certain) | {f for f in uncertain if (w >> uidx[f]) & 1}
        mw = plangen_lib.materialize(rules, world)
        for f in M:
            assert ((tt[f] >> w) & 1) == (f in mw), f'world {w}: {f} disagrees with world-by-world materialization'
        assert not (mw - M), 'world-by-world materialization derived a fact outside M'

    wit = witnesses(M, inst, ids)
    cert_ids = {ids[f] for f in certain}
    id_of_unc = {i: ids[f] for f, i in uidx.items()}

    tt_bot = tt.get((BOT, ()), 0)
    p_bot = pr(tt_bot)
    p_cons = 1 - p_bot
    out = dict(n_uncertain=n, n_certain=len(certain), worlds=N, D=D, ids=ids,
               bot_in_M=(BOT, ()) in M, pr_bot=p_bot, pr_cons=p_cons, facts={}, instances=inst)

    for f in sorted(M):
        x = tt[f]
        nonmin = 0
        for i in range(n): nonmin |= (x << (1 << i)) & pats[i]
        minimal = x & ~nonmin
        dnf_tt = sorted(sorted(id_of_unc[i] for i in range(n) if (int(w) >> i) & 1) for w in set_bits(minimal, n))
        dnf_sym = sorted(sorted(c) for c in minimize_sets([c - cert_ids for c in wit[f]]))
        assert dnf_tt == dnf_sym, f'{f}: the two lineage computations differ\n{dnf_tt}\n{dnf_sym}'
        lin_all = sorted(sorted(c) for c in wit[f])
        p = pr(x)
        if any(not c for c in dnf_tt):
            read_once = True
        else:
            tree = readonce_lib.factor([frozenset(c) for c in dnf_tt])
            read_once = tree is not None
            if read_once:
                pf = readonce_lib.prob(tree, {ids[u]: float(prob[u]) for u in uncertain})
                assert abs(pf - float(p)) < 1e-9, f'{f}: read-once evaluation {pf} differs from enumeration {float(p)}'
        p_and_cons = pr(x & ~tt_bot)
        derived = any(h == f and f not in body for h, body in inst)
        out['facts'][f] = dict(
            asserted=f in prob, derived=derived, p_asserted=prob.get(f), pr=p,
            pr_cond=(p_and_cons / p_cons) if p_cons > 0 else None,
            pr_or_bot=pr(x | tt_bot), pr_and_cons=p_and_cons,
            lineage=lin_all, lineage_uncertain=dnf_tt, read_once=read_once)
        if p_cons > 0 and f != (BOT, ()):
            lhs = out['facts'][f]['pr_cond']
            rhs = (out['facts'][f]['pr_or_bot'] - p_bot) / p_cons
            assert lhs == rhs, f'{f}: equation (rescale) fails'
    return out
