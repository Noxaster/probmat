# -*- coding: utf-8 -*-
"""Read-once test for monotone DNFs and their exact probability in linear time (recursive cograph decomposition plus a product check).
Input: terms = the list of minimal justifications (frozensets, already an antichain).
Principle (Gurvich 1977; Golumbic-Mintz-Rotics 2006): a monotone function is read-once iff its co-occurrence graph is a cograph and normal.
Recursion: co-occurrence graph disconnected => OR decomposition; complement disconnected => must be exactly the Cartesian product of the projections => AND decomposition; both connected => contains a P4 => not read-once."""
from itertools import product

def _components(vertices, adj):
    seen, comps = set(), []
    for v in vertices:
        if v in seen: continue
        stack, comp = [v], set()
        seen.add(v)
        while stack:
            u = stack.pop(); comp.add(u)
            for w in adj[u]:
                if w not in seen: seen.add(w); stack.append(w)
        comps.append(frozenset(comp))
    return comps

def _minimize(terms):
    out = []
    for t in sorted(set(terms), key=len):
        if not any(m <= t for m in out): out.append(t)
    return out

def factor(terms):
    """Return the read-once factor tree ('var',x) / ('and',[...]) / ('or',[...]); None if the DNF is not read-once."""
    terms = _minimize(terms)
    if not terms: return ('false',)
    if len(terms) == 1:
        t = sorted(terms[0])
        return ('var', t[0]) if len(t) == 1 else ('and', [('var', x) for x in t])
    V = sorted(set().union(*terms))
    co = {v: set() for v in V}
    for t in terms:
        for a in t:
            co[a] |= (t - {a})
    comps = _components(V, co)
    if len(comps) > 1:
        kids = []
        for C in comps:
            sub = factor([t for t in terms if t <= C])
            if sub is None: return None
            kids.append(sub)
        return ('or', kids)
    Vs = set(V)
    comp_adj = {v: (Vs - co[v] - {v}) for v in V}
    ccomps = _components(V, comp_adj)
    if len(ccomps) == 1:
        return None                                   # G and its complement are both connected => contains a P4 => not read-once
    projs = [set(frozenset(t & D) for t in terms) for D in ccomps]
    if any(frozenset() in P for P in projs): return None
    n = 1
    for P in projs: n *= len(P)
    if n != len(terms): return None                   # not a Cartesian product => not normal => not read-once
    tset = set(terms)
    for combo in product(*projs):
        if frozenset().union(*combo) not in tset: return None
    kids = []
    for P in projs:
        sub = factor(list(P))
        if sub is None: return None
        kids.append(sub)
    return ('and', kids)

def prob(tree, p):
    k = tree[0]
    if k == 'false': return 0.0
    if k == 'var': return p[tree[1]]
    if k == 'and':
        r = 1.0
        for c in tree[1]: r *= prob(c, p)
        return r
    r = 1.0                                           # 'or': the subtrees use pairwise disjoint variables => independent
    for c in tree[1]: r *= (1.0 - prob(c, p))
    return 1.0 - r
