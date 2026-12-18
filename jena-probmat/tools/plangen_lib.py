#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
plangen_lib: helpers of the Python reference planner (not the implementation)
================================================================
- Atoms of a rule: (predicate, variable string); each character of the string is a variable, and its length is the arity.
  Unfolded atoms are written (predicate, tuple of terms); constants start with '#', variables with '?'.
- Convention: every predicate may occur directly in the ABox, so every intermediate CQ of the unfolding belongs to the UCQ.

Provides:
  unfold()           unfolds the atomic query P(#a[,#c]) into a minimal UCQ (cores, redundancy removal by homomorphisms, absorption test)
  star_report()      separator check of a star-shaped UCQ (link(a,y) AND guard(y,...))
  materialize()/prob()  materializes world by world with all rules and computes probabilities by brute force (exact fractions)
  emit_star_sparql() generates SPARQL from a star-shaped UCQ (log/exp from the math: namespace)
"""
import os, sys, itertools, importlib.util, time
from collections import defaultdict
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, fname):
    sp = importlib.util.spec_from_file_location(name, os.path.join(HERE, fname))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m


# ---------------------------------------------------------------- basic CQ operations
def is_var(t): return t.startswith('?')

def hom(src, dst, steps=None):
    """Is there a homomorphism from CQ src to CQ dst (constants fixed)? If so, dst implies src.
    steps: a Steps budget charged per candidate atom tried (the search is exponential in the worst case)."""
    src = sorted(src, key=lambda a: -sum(is_var(t) for t in a[1]))
    by = defaultdict(list)
    for p, args in dst: by[p].append(args)
    def bt(i, m):
        if i == len(src): return True
        p, args = src[i]
        for cand in by.get(p, ()):
            if steps is not None: steps.take()
            m2, ok = dict(m), True
            for s, d in zip(args, cand):
                if is_var(s):
                    if m2.setdefault(s, d) != d: ok = False; break
                elif s != d: ok = False; break
            if ok and bt(i + 1, m2): return True
        return False
    return bt(0, {})

def core(cq, steps=None):
    """Remove redundant atoms until none can be removed (yields the core, equivalent to the original CQ)."""
    cq = set(cq); changed = True
    while changed:
        changed = False
        for a in sorted(cq):
            smaller = cq - {a}
            if smaller and hom(cq, smaller, steps):
                cq = smaller; changed = True; break
    return frozenset(cq)

def canon(cq):
    atoms = sorted(cq, key=lambda a: (a[0], tuple(t if not is_var(t) else '?' for t in a[1])))
    ren, out = {}, []
    for p, args in atoms:
        out.append((p, tuple(t if not is_var(t) else ren.setdefault(t, f"?{len(ren)}") for t in args)))
    return frozenset(out)

class StepLimit(Exception):
    """Raised by Steps.take when an unfolding exceeds its cap."""


class Steps:
    """A work budget for unfolding, counted in steps (expansions, homomorphism tests and the candidate atoms tried in
    them), so that a cap gives the same result on every machine and under any load. The cap is enforced only while
    `capped` is set; the steps taken before still count. seconds adds a cap on the wall-clock time, which depends
    on the load."""

    def __init__(self, limit=None, seconds=None):
        self.limit, self.n, self.capped = limit, 0, True
        self.deadline = None if seconds is None else time.time() + seconds

    def take(self, k=1):
        self.n += k
        if not self.capped: return
        if self.limit is not None and self.n > self.limit: raise StepLimit()
        if self.deadline is not None and time.time() > self.deadline: raise StepLimit()


def pred_index(ucq):
    """The positions of the CQs of ucq by their set of relations."""
    index = defaultdict(list)
    for j, c in enumerate(ucq): index[frozenset(p for p, _ in c)].append(j)
    return index


def candidates(index, cq):
    """The positions of the CQs in index whose relations all occur in cq: only they can map into cq."""
    ps = frozenset(p for p, _ in cq)
    if len(index) < (1 << len(ps)):
        for key, js in index.items():
            if key <= ps: yield from js
    else:
        items = sorted(ps)
        for k in range(len(items) + 1):
            for sub in itertools.combinations(items, k):
                yield from index.get(frozenset(sub), ())


def absorbed(cq, ucq, index, steps=None):
    """Whether some CQ of ucq maps into cq (index = pred_index(ucq))."""
    for j in candidates(index, cq):
        if steps is not None: steps.take()
        if hom(ucq[j], cq, steps): return True
    return False


def minimize(ucq, steps=None):
    """Take the core of each CQ, then drop the CQs that another CQ implies (keep one of equivalent CQs).
    Only CQs whose relations all occur in a CQ can map into it, so each CQ is tested against those alone; the result
    is the same as testing every pair. steps: a Steps budget charged per test and per atom tried in a test."""
    ucq = list({canon(core(c, steps)) for c in ucq})
    if steps is not None: steps.take(len(ucq))
    index = pred_index(ucq)
    keep = []
    for i, c in enumerate(ucq):
        drop = False
        for j in candidates(index, c):
            if j == i: continue
            if steps is not None: steps.take()
            d = ucq[j]
            if hom(d, c, steps) and not (hom(c, d, steps) and j > i): drop = True; break
        if not drop: keep.append(c)
    return keep

def show(cq):
    return " ∧ ".join(f"{p}({','.join(t.lstrip('#') if not is_var(t) else t for t in args)})"
                      for p, args in sorted(cq))


# ---------------------------------------------------------------- unfolding
class Unfolder:
    def __init__(self, byhead):
        self.byhead = byhead; self._fresh = itertools.count()

    def expand_atom(self, atom):
        pred, args = atom
        for body, head in self.byhead.get(pred, ()):
            hv = head[1]
            if len(hv) != len(args): continue
            sub, ok = {}, True
            for v, t in zip(hv, args):
                if v in sub and sub[v] != t: ok = False; break
                sub[v] = t
            if not ok: continue
            for a in body:
                for v in a[1]:
                    if v not in sub: sub[v] = f"?v{next(self._fresh)}"
            yield [(a[0], tuple(sub[v] for v in a[1])) for a in body]

    def unfold(self, pred, consts, max_depth=8, max_atoms=6, max_cqs=300):
        """Return (minimal UCQ, depth, status). Status:
             'bounded'    every new CQ of some round is absorbed by existing CQs => the UCQ is exact and bounded;
             'not-stable' new CQs that are not absorbed remain at max_depth, or the minimal UCQ exceeds max_cqs CQs;
             'truncated'  CQs that are not absorbed and exceed max_atoms were cut => no conclusion that it is bounded.
        The last two only mean "boundedness not proved"; the generator treats them as unbounded (the safe side)."""
        q = frozenset([(pred, tuple(consts))])
        ucq, frontier, truncated = [q], [q], False
        for depth in range(1, max_depth + 1):
            if len(ucq) > max_cqs:
                return ucq, depth - 1, 'not-stable'
            new = []
            for cq in frontier:
                for atom in cq:
                    if atom[0] not in self.byhead: continue
                    for body in self.expand_atom(atom):
                        nc = core(frozenset((cq - {atom}) | set(body)))
                        if any(hom(d, nc) for d in ucq): continue      # already absorbed
                        if len(nc) > max_atoms: truncated = True; continue
                        new.append(nc)
            if not new:
                return ucq, depth, ('truncated' if truncated else 'bounded')
            merged = minimize(ucq + new); old = set(ucq)
            frontier = [c for c in merged if c not in old]; ucq = merged
            if not frontier:
                return ucq, depth, ('truncated' if truncated else 'bounded')
        return ucq, max_depth, ('truncated' if truncated else 'not-stable')


# ---------------------------------------------------------------- separator check of star-shaped UCQs
def star_report(ucq, const='#a'):
    """A UCQ is star-shaped when all its multi-atom CQs have the form link(a,y) AND guard(y,...) (exactly one shared variable y).
    Returns a dict: singles, links{relation: position of y}, guards{relation: set of positions of y},
    inverted (guard relations in which y occurs in both positions), uniform (whether every link has the same set of guards)."""
    singles = [c for c in ucq if len(c) == 1]
    multis = [c for c in ucq if len(c) >= 2]
    rep = dict(singles=singles, star=True, links=defaultdict(set), guards=defaultdict(set),
               pairs=defaultdict(set))
    for cq in multis:
        if len(cq) != 2: rep['star'] = False; continue
        vs = [t for a in cq for t in a[1] if is_var(t)]
        shared = {v for v in vs if vs.count(v) >= 2}
        lk = [a for a in cq if const in a[1]]
        if len(shared) != 1 or len(lk) != 1: rep['star'] = False; continue
        y = shared.pop(); l = lk[0]; g = [a for a in cq if a is not l][0]
        lpos = tuple(i for i, t in enumerate(l[1]) if t == y)
        gpos = tuple(i for i, t in enumerate(g[1]) if t == y)
        rep['links'][l[0]].add(lpos); rep['guards'][g[0]].add(gpos)
        rep['pairs'][(l[0], lpos)].add((g[0], gpos))
    rep['inverted'] = sorted(r for r, s in rep['guards'].items() if len(s) > 1)
    gsets = list(rep['pairs'].values())
    rep['uniform'] = all(s == gsets[0] for s in gsets) if gsets else True
    return rep


# ---------------------------------------------------------------- brute force: materialization world by world
def materialize(rules, facts):
    db = set(facts); by = defaultdict(set)
    for p, a in db: by[p].add(a)
    changed = True
    while changed:
        changed = False
        for body, head in rules:
            envs = [{}]
            for pred, vs in body:
                nxt = []
                for env in envs:
                    for args in by.get(pred, ()):
                        if len(args) != len(vs): continue
                        e = dict(env); ok = True
                        for v, t in zip(vs, args):
                            if e.setdefault(v, t) != t: ok = False; break
                        if ok: nxt.append(e)
                envs = nxt
                if not envs: break
            for env in envs:
                if any(v not in env for v in head[1]): continue
                f = (head[0], tuple(env[v] for v in head[1]))
                if f not in db: db.add(f); by[f[0]].add(f[1]); changed = True
    return db

def prob(rules, facts_p, event):
    """facts_p: {(predicate, tuple of constants): Fraction}; event(materialization) -> bool. Exact fractions."""
    items = list(facts_p.items()); tot = F(0)
    for bits in itertools.product([0, 1], repeat=len(items)):
        w = F(1); world = set()
        for (f, p), b in zip(items, bits):
            w *= p if b else 1 - p
            if b: world.add(f)
        if event(materialize(rules, world)): tot += w
    return tot


# ---------------------------------------------------------------- SPARQL generation (star-shaped, uniform, no inversion)
MATH = "http://www.w3.org/2005/xpath-functions/math#"

def _pattern(atom, node, pvar):
    """A probabilistic fact is a node: ?t :s ?s ; :pr ?predicate ; :o ?o ; :p ?probability. Class assertions have :pr rdf:type."""
    pred, args = atom
    term = lambda a: '?x' if a.startswith('#') else ('?' + a.lstrip('?') if is_var(a) else a)
    if len(args) == 1:
        return f"{node} :s {term(args[0])} ; :pr rdf:type ; :o :{pred} ; :p {pvar} ."
    return f"{node} :s {term(args[0])} ; :pr :{pred} ; :o {term(args[1])} ; :p {pvar} ."

def emit_star_sparql(ucq, const='#a'):
    rep = star_report(ucq, const)
    assert rep['star'] and not rep['inverted'] and rep['uniform'], "only star-shaped, uniform UCQs without inversion are supported"
    links, guards = [], []
    for cq in ucq:
        if len(cq) != 2: continue
        vs = [t for a in cq for t in a[1] if is_var(t)]
        y = [v for v in vs if vs.count(v) >= 2][0]
        l = [a for a in cq if const in a[1]][0]; g = [a for a in cq if a is not l][0]
        ren = lambda a: (a[0], tuple('?y' if t == y else ('?z' if is_var(t) else t) for t in a[1]))
        if ren(l) not in links: links.append(ren(l))
        if ren(g) not in guards: guards.append(ren(g))
    s_br = "\n        UNION ".join("{ " + _pattern(a, '?t', '?q') + " }" for c in rep['singles'] for a in c)
    l_br = "\n            UNION ".join("{ " + _pattern(a, '?l', '?p_l') + " }" for a in links)
    g_br = "\n            UNION ".join("{ " + _pattern(a, '?g', '?p_g') + " }" for a in guards)
    return f"""PREFIX : <http://ex.org/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
PREFIX math: <{MATH}>
SELECT ?x (1 - math:exp(SUM(math:log(1 - ?q))) AS ?prob) WHERE {{
  {{ SELECT DISTINCT ?x ?t ?q WHERE {{
        {s_br}
  }} }}
  UNION
  {{ {{ SELECT ?x ?y (1 - math:exp(SUM(math:log(1 - ?p_l))) AS ?pL) WHERE {{
        SELECT DISTINCT ?x ?y ?l ?p_l WHERE {{
            {l_br}
        }} }} GROUP BY ?x ?y }}
     {{ SELECT ?y (1 - math:exp(SUM(math:log(1 - ?p_g))) AS ?pG) WHERE {{
        SELECT DISTINCT ?y ?g ?p_g WHERE {{
            {g_br}
        }} }} GROUP BY ?y }}
     BIND(?pL * ?pG AS ?q) }}
}} GROUP BY ?x"""
