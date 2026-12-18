#!/usr/bin/env python3
"""
ProbMat plan generator: one plan per relation, and SPARQL safe plans for the Java side to run in ARQ.

For every relation of a required tbox.ttl, the generator derives its rules from that TBox and
  * classifies the relation with probmat_tbox_lib.classify_relations and picks the plan:
    L0 and L1-safe -> safe, L1-inversion -> guarded, L1-nonhier -> lineage,
    L2 -> closure for a transitive property and lineage otherwise (L1-undetermined, a cap without recursion, ->
    lineage with a fallback note); every rewriting is unfolded within CAPS, counted in steps, not seconds, so the
    result does not depend on the load, and a rewriting of single atoms has no cap: such a relation is L0 and its
    safe plan is the independent union of its atoms, however many;
  * for safe and guarded relations, compiles the minimized rewriting into a lifted plan and renders it as one
    SPARQL 1.1 query over RDF-star annotations (<< s p o >> pm:prob ?p) that returns (?a [?c] ?p);
  * for guarded relations, derives the data guard of the inversion;
  * splits the rewriting of bottom into groups, decides their safety, and lists the groups each relation touches,
    without enumerating that rewriting (bottom_groups; a bottom rule whose rewriting does not end within the caps
    gives a coarse group, flagged in plans.json);
  * marks a relation whose single atom entails bottom as unsatisfiable (Pr(f | cons) = 0), and a relation with
    proofs that entail bottom as condition_on_lineage, even when its other proofs touch groups with bottom rules;
  * lists the relations whose derivations the lineage recorder has to keep: record_plans for the plans alone, and
    record for the plans and the conditioning on the groups of bottom, which an inconsistent graph needs.

Lifted plan construction (the star class of Theorem thm:sources, so no general Dalvi-Suciu compiler):
  1. shatter: every variable either equals one of the constants in scope or is fresh, that is, different from all
     of them; minimize with homomorphisms that map variables to variables only;
  2. independent union of the CQs that share no atom type, where the type of an atom is its relation and the
     pattern of its constants; atoms of different types never match the same fact;
  3. a single CQ is the independent join of its units (connected components over variables); units that share
     a type are combined by inclusion-exclusion;
  4. a component of several CQs is factored into a product of unions over disjoint units when it is one (the
     AND step of a read-once factorization), or expanded on a ground fact (Shannon), or projected on a separator:
     the root variable of every unit, which must sit at the same position in every atom of a shared type
     (guarded plans waive this condition; the data guard makes the projection exact);
  5. after a projection the root becomes a new constant ?dK and the rest is shattered again.

Usage: python3 plangen.py <dataset data dir> <output dir> [--check]
  --check evaluates every safe and guarded plan in Python on every instance and compares with truth.json.
"""
import os, sys
if os.environ.get('PYTHONHASHSEED') != '0':
    os.execvpe(sys.executable, [sys.executable] + sys.argv, {**os.environ, 'PYTHONHASHSEED': '0'})
import argparse, itertools, json
from collections import defaultdict
from fractions import Fraction

TOOLS = os.environ.get('PROBMAT_TOOLS', os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)
import probmat_tbox_lib as T  # noqa: E402
import plangen_lib as PL  # noqa: E402

EX = 'http://ex.org/o#'
BOT = 'Bot'
PREFIXES = ('PREFIX : <http://ex.org/o#>\nPREFIX pm: <http://ex.org/probmat#>\n'
            'PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\n'
            'PREFIX math: <http://www.w3.org/2005/xpath-functions/math#>\n')


class Unsupported(Exception):
    pass


def is_var(t): return t.startswith('?')
def is_const(t): return t.startswith('#')


# ---------------------------------------------------------------- CQs: homomorphisms that keep variables variables
def hom(src, dst):
    """A homomorphism from src to dst that fixes constants and maps variables to variables (fresh stays fresh)."""
    src = sorted(src, key=lambda a: -sum(is_var(t) for t in a[1]))
    by = defaultdict(list)
    for p, args in dst: by[p].append(args)

    def bt(i, m):
        if i == len(src): return True
        p, args = src[i]
        for cand in by.get(p, ()):
            if len(cand) != len(args): continue
            m2, ok = dict(m), True
            for s, d in zip(args, cand):
                if is_var(s):
                    if not is_var(d) or m2.setdefault(s, d) != d: ok = False; break
                elif s != d: ok = False; break
            if ok and bt(i + 1, m2): return True
        return False
    return bt(0, {})


def core(cq):
    cq, changed = set(cq), True
    while changed:
        changed = False
        for a in sorted(cq):
            smaller = cq - {a}
            if smaller and hom(cq, smaller):
                cq, changed = smaller, True
                break
    return frozenset(cq)


def canon(cq):
    atoms = sorted(cq, key=lambda a: (a[0], tuple(t if not is_var(t) else '?' for t in a[1])))
    ren, out = {}, []
    for p, args in atoms:
        out.append((p, tuple(t if not is_var(t) else ren.setdefault(t, f'?u{len(ren)}') for t in args)))
    return frozenset(out)


def minimize(ucq):
    """The cores of the CQs without the CQs that another one implies, sorted. A CQ can only map into a CQ that holds all
    its relations, so each CQ is tested against those alone (PL.candidates); the result is that of testing all pairs."""
    ucq = list({canon(core(c)) for c in ucq})
    index = PL.pred_index(ucq)
    keep = []
    for i, c in enumerate(ucq):
        if any(j != i and hom(ucq[j], c) and not (hom(c, ucq[j]) and j > i) for j in PL.candidates(index, c)):
            continue
        keep.append(c)
    return sorted(keep, key=lambda c: sorted(c))


def shatter(ucq, scope):
    out = []
    for cq in ucq:
        vs = sorted({t for _, args in cq for t in args if is_var(t)})
        for choice in itertools.product(*[list(scope) + [None] for _ in vs]):
            sub = {v: c for v, c in zip(vs, choice) if c is not None}
            out.append(frozenset((p, tuple(sub.get(t, t) for t in args)) for p, args in cq))
    return minimize(out)


def atype(atom):
    p, args = atom
    return (p, tuple(t if is_const(t) else '*' for t in args))


def units_of(cq):
    atoms = sorted(cq)
    parent = list(range(len(atoms)))

    def find(i):
        while parent[i] != i: parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for i, j in itertools.combinations(range(len(atoms)), 2):
        if {t for t in atoms[i][1] if is_var(t)} & {t for t in atoms[j][1] if is_var(t)}:
            parent[find(i)] = find(j)
    groups = defaultdict(list)
    for i, a in enumerate(atoms): groups[find(i)].append(a)
    return frozenset(canon(g) for g in groups.values())


def types(units):
    return {atype(a) for u in units for a in u}


def components(items, linked):
    parent = list(range(len(items)))

    def find(i):
        while parent[i] != i: parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for i, j in itertools.combinations(range(len(items)), 2):
        if linked(items[i], items[j]): parent[find(i)] = find(j)
    groups = defaultdict(list)
    for i, x in enumerate(items): groups[find(i)].append(x)
    return list(groups.values())


def components_by(items, keys):
    """components(items, linked) for linked(a, b) = keys(a) & keys(b) nonempty, through one union-find over the keys
    instead of all pairs; the same groups in the same order (by their first item)."""
    parent = list(range(len(items)))

    def find(i):
        while parent[i] != i: parent[i] = parent[parent[i]]; i = parent[i]
        return i
    first = {}
    for i, x in enumerate(items):
        for k in keys(x):
            j = first.setdefault(k, i)
            if j != i: parent[find(i)] = find(j)
    groups = defaultdict(list)
    for i, x in enumerate(items): groups[find(i)].append(x)
    return list(groups.values())


# ---------------------------------------------------------------- lifted plans
class Compiler:
    def __init__(self, guarded=False):
        self.guarded = guarded
        self.next_d = 0

    def compile(self, ucq, scope):
        return self.plan([units_of(c) for c in shatter(ucq, scope)], scope)

    def plan(self, cqs, scope):
        cqs = self.absorb(cqs)
        if not cqs: return ('const', 0)
        if any(not c for c in cqs): return ('const', 1)
        comps = components_by(cqs, types)
        if len(comps) > 1:
            return ('or', [self.plan(c, scope) for c in comps])
        if len(cqs) == 1:
            groups = components_by(sorted(cqs[0], key=sorted), lambda u: types([u]))
            if len(groups) > 1:
                return ('and', [self.plan([frozenset(g)], scope) for g in groups])
            if len(groups[0]) == 1:
                u = groups[0][0]
                if all(not is_var(t) for _, args in u for t in args):
                    return ('fact', next(iter(u)))
                return self.project([cqs[0]], scope)
            g = groups[0]
            terms = []
            for k in range(1, len(g) + 1):
                for sub in itertools.combinations(g, k):
                    terms.append(((-1) ** (k + 1), self.plan([frozenset([u]) for u in sub], scope)))
            return ('sum', terms)
        f = self.factor(cqs)
        if f:
            return ('and', [self.plan(part, scope) for part in f])
        ground = sorted({u for c in cqs for u in c if all(not is_var(t) for _, args in u for t in args)}, key=sorted)
        if ground:
            g = ground[0]
            hi = [frozenset(c - {g}) for c in cqs]
            lo = [c for c in cqs if g not in c]
            return ('shannon', next(iter(g)), self.plan(hi, scope), self.plan(lo, scope))
        return self.project(cqs, scope)

    @staticmethod
    def absorb(cqs):
        """Drop the CQs (sets of units) that hold another CQ; the proper subsets of a CQ are looked up, not scanned."""
        cqs = list(dict.fromkeys(cqs))
        have = set(cqs)
        big = max((len(c) for c in cqs), default=0) > 12

        def holds_another(c):
            if big: return any(d != c and d <= c for d in cqs)
            units = sorted(c, key=sorted)
            return any(frozenset(sub) in have for k in range(len(units)) for sub in itertools.combinations(units, k))
        return [c for c in cqs if not holds_another(c)]

    @staticmethod
    def factor(cqs):
        us = sorted({u for c in cqs for u in c}, key=sorted)
        idx = {u: i for i, u in enumerate(us)}
        together = [[False] * len(us) for _ in us]
        for c in cqs:
            for a, b in itertools.combinations(c, 2):
                together[idx[a]][idx[b]] = together[idx[b]][idx[a]] = True
        parts = components(us, lambda a, b: not together[idx[a]][idx[b]])
        if len(parts) < 2: return None
        sets = [set(p) for p in parts]
        for i, j in itertools.combinations(range(len(sets)), 2):
            if types(sets[i]) & types(sets[j]): return None
        proj = [sorted({frozenset(c & s) for c in cqs}, key=lambda x: sorted(map(sorted, x))) for s in sets]
        if any(not p for pr in proj for p in pr): return None
        prod = {frozenset().union(*combo) for combo in itertools.product(*proj)}
        if prod != set(cqs): return None
        return proj

    def project(self, cqs, scope):
        roots, anchors = [], []
        for c in cqs:
            if len(c) != 1: raise Unsupported(f'separator over a CQ with several units: {c}')
            u = next(iter(c))
            rs = {t for _, args in u if any(is_const(x) for x in args) for t in args if is_var(t)}
            if len(rs) != 1: raise Unsupported(f'no unique root in {sorted(u)}')
            r = rs.pop()
            if any(r not in args for _, args in u): raise Unsupported(f'root {r} misses an atom of {sorted(u)}')
            roots.append(r)
            anchors.append(sorted(a for a in u if any(is_const(x) for x in a[1])))
        position = {}
        inverted = set()
        for c, r in zip(cqs, roots):
            for a in next(iter(c)):
                pos = tuple(i for i, t in enumerate(a[1]) if t == r)
                if position.setdefault(atype(a), pos) != pos: inverted.add(a[0])
        if inverted and not self.guarded:
            raise Unsupported(f'inversion on {sorted(inverted)}: no separator')
        self.next_d += 1
        d = f'#d{self.next_d}'
        inner = []
        renamed_anchors = []
        for c, r, anc in zip(cqs, roots, anchors):
            u = next(iter(c))
            inner.append(frozenset((p, tuple(d if t == r else t for t in args)) for p, args in u))
            renamed_anchors.append([(p, tuple(d if t == r else t for t in args)) for p, args in anc])
        new_scope = list(scope) + [d]
        child = self.plan([units_of(c) for c in shatter(inner, new_scope)], new_scope)
        return ('project', d, renamed_anchors, child, sorted(inverted))


# ---------------------------------------------------------------- evaluation of a plan in Python (for --check)
def evaluate(node, env, prob, individuals):
    k = node[0]
    if k == 'const': return Fraction(node[1])
    if k == 'fact':
        p, args = node[1]
        return prob.get((p, tuple(env.get(t, t) for t in args)), Fraction(0))
    if k == 'or':
        r = Fraction(1)
        for c in node[1]: r *= 1 - evaluate(c, env, prob, individuals)
        return 1 - r
    if k == 'and':
        r = Fraction(1)
        for c in node[1]: r *= evaluate(c, env, prob, individuals)
        return r
    if k == 'sum':
        return sum(coef * evaluate(c, env, prob, individuals) for coef, c in node[1])
    if k == 'shannon':
        p, args = node[1]
        pg = prob.get((p, tuple(env.get(t, t) for t in args)), Fraction(0))
        return pg * evaluate(node[2], env, prob, individuals) + (1 - pg) * evaluate(node[3], env, prob, individuals)
    if k == 'project':
        d, child = node[1], node[3]
        r = Fraction(1)
        taken = set(env.values())
        for x in individuals:
            if x in taken: continue
            r *= 1 - evaluate(child, {**env, d: x}, prob, individuals)
        return 1 - r
    raise ValueError(k)


# ---------------------------------------------------------------- SPARQL rendering
class Renderer:
    def __init__(self):
        self.n = 0
        self.depth = 0

    def fresh(self, prefix):
        self.n += 1
        return f'?{prefix}{self.n}'

    @staticmethod
    def term(t):
        return '?' + t[1:] if is_const(t) else '?' + t[1:].replace('u', 'w')

    def pattern(self, atom):
        p, args = atom
        if len(args) == 1: return f'{self.term(args[0])} rdf:type :{p}'
        return f'{self.term(args[0])} :{p} {self.term(args[1])}'

    def render(self, node, scope, driver):
        """Patterns to append after the driver, and an expression for the node's probability."""
        k = node[0]
        if k == 'const': return [], f'{node[1]}.0'
        if k == 'fact':
            v = self.fresh('f')
            return [f'OPTIONAL {{ << {self.pattern(node[1])} >> pm:prob {v} }}'], f'COALESCE({v}, 0.0)'
        if k in ('or', 'and', 'sum'):
            pats, exprs = [], []
            items = node[1] if k != 'sum' else [c for _, c in node[1]]
            for c in items:
                p, e = self.render(c, scope, driver)
                pats += p; exprs.append(e)
            if k == 'or':
                acc = '0.0'
                for e in exprs:
                    v = self.fresh('or')
                    pats.append(f'BIND(({acc} + (1.0 - {acc}) * ({e})) AS {v})')
                    acc = v
                return pats, acc
            if k == 'and': return pats, '(' + ' * '.join(f'({e})' for e in exprs) + ')'
            return pats, '(' + ' + '.join(f'({coef}) * ({e})' for (coef, _), e in zip(node[1], exprs)) + ')'
        if k == 'shannon':
            pg, eg = self.render(('fact', node[1]), scope, driver)
            ph, eh = self.render(node[2], scope, driver)
            pl, el = self.render(node[3], scope, driver)
            return pg + ph + pl, f'(({eg}) * ({eh}) + (1.0 - {eg}) * ({el}))'
        if k == 'project':
            d, anchors, child = node[1], node[2], node[3]
            svars = ' '.join(self.term(s) for s in scope)
            dv = self.term(d)
            union = ' UNION '.join('{ ' + ' . '.join(self.pattern(a) for a in anc) + ' }' for anc in anchors)
            filt = ' && '.join(f'!sameTerm({dv}, {self.term(s)})' for s in scope)
            # The aggregate is grouped by the scope and left-joined to the enclosing node on it, so a top-level
            # projection whose anchor branches all bind the scope needs no copy of the answer driver (the UNION of
            # all CQs, which large guarded plans would otherwise repeat in each of their projections); a nested
            # projection keeps the anchor chain of its parent
            bound = all({t for a in anc for t in a[1]} >= set(scope) for anc in anchors)
            chain = driver if self.depth or not bound else ''
            inner_driver = (f'{{ SELECT DISTINCT {svars} {dv} WHERE {{ {chain} {union} FILTER({filt}) }} }}')
            self.depth += 1
            cpats, cexpr = self.render(child, list(scope) + [d], inner_driver)
            self.depth -= 1
            g, c = self.fresh('g'), self.fresh('c')
            agg = (f'IF(SUM(IF({c} >= 1.0, 1, 0)) > 0, 1.0, '
                   f'pm:oneMinusExp(SUM(IF({c} < 1.0, pm:log1m({c}), 0.0))))')
            sub = (f'OPTIONAL {{ SELECT {svars} ({agg} AS {g}) WHERE {{ {inner_driver} {" ".join(cpats)} '
                   f'BIND({cexpr} AS {c}) }} GROUP BY {svars} }}')
            return [sub], f'COALESCE({g}, 0.0)'
        raise ValueError(k)

    def part(self, ucq, plan, scope, distinct):
        svars = ' '.join(self.term(s) for s in scope)
        union = ' UNION '.join('{ ' + ' . '.join(self.pattern(a) for a in sorted(cq)) + ' }' for cq in ucq)
        filt = ' FILTER(!sameTerm(?a, ?c))' if distinct else ''
        driver = f'{{ SELECT DISTINCT {svars} WHERE {{ {union}{filt} }} }}'
        pats, expr = self.render(plan, scope, driver)
        body = '\n    '.join([driver] + pats)
        return f'SELECT {svars} ?p WHERE {{\n    {body}\n    BIND({expr} AS ?p)\n  }}'

    def query(self, ucq, plan, arity, ucq_eq=None, plan_eq=None):
        """Arity 1: one part. Arity 2: the part for a != c and the part for a = c, which shatters the answer tuple."""
        if arity == 1:
            return f'{PREFIXES}{self.part(ucq, plan, ["#a"], False)}\n'
        neq = self.part(ucq, plan, ['#a', '#c'], True)
        eq = self.part(ucq_eq, plan_eq, ['#a'], False)
        return (f'{PREFIXES}SELECT ?a ?c ?p WHERE {{\n  {{ {neq} }}\n  UNION\n'
                f'  {{ SELECT ?a (?a AS ?c) ?p WHERE {{ {{ {eq} }} }} }}\n}}\n')


# ---------------------------------------------------------------- the TBox side
# Caps of every unfolding. steps (expansions and homomorphism tests, probmat_tbox_lib.Unfolder.unfold_query) make
# the levels independent of the machine and its load; rewritings whose CQs all have one atom have no cap (they
# always end).
CAPS = dict(max_depth=40, max_atoms=5, max_cqs=300, steps=T.DEFAULT_STEPS)
# Caps of the unfolding of one bottom rule whose rewriting is computed explicitly (bottom_groups). CQs of up to 12
# atoms and 20,000,000 steps let the rewritings end that the complete unfolding of bottom (unfold_from) finishes
# on random TBoxes, and bound the work on an unbounded one.
BOTTOM_CAPS = dict(max_depth=40, max_atoms=12, max_cqs=100000, steps=10 * T.DEFAULT_STEPS)
# All explicit unfoldings of one family together take at most this many steps; the rules left over
# are coarsened.
BOTTOM_TOTAL_STEPS = 100 * T.DEFAULT_STEPS


def onto_from_rules(rules, name):
    """Classifier input for internal rule-level tests."""
    o = T.Onto(name)
    for body, head in rules:
        trans = len(body) == 2 and len(head[1]) == 2 and body[0][0] == body[1][0] == head[0] \
            and body[0][1][1] == body[1][1][0] and head[1] == (body[0][1][0], body[1][1][1])
        o.add(list(body), head, '★transitive' if trans else ('★disjoint' if head[0] == BOT else 'r'))
    return o


def load_rules(path):
    with open(path, encoding='utf-8') as fh:
        return [([(r, tuple(v)) for r, v in x['body']], (x['head'][0], tuple(x['head'][1]))) for x in json.load(fh)]


def local(iri):
    return iri[len(EX):] if iri.startswith(EX) else iri


def unfold_from(U, start, max_depth=40):
    """The complete unfolding of the rewriting of bottom from the bottom rule bodies start. build_family computes the
    groups with bottom_groups instead; the tests compare the two."""
    ucq = PL.minimize([PL.core(c) for c in start]); frontier = list(ucq)
    for _ in range(max_depth):
        new = []
        for cq in frontier:
            for atom in cq:
                if atom[0] not in U.byhead: continue
                for nc in U.expand(cq, atom):
                    nc = PL.core(nc)
                    if any(PL.hom(d, nc) for d in ucq): continue
                    new.append(nc)
        if not new: return ucq, True
        merged = PL.minimize(ucq + new); old = set(ucq)
        frontier = [c for c in merged if c not in old]; ucq = merged
        if not frontier: return ucq, True
    return ucq, False


def guard_of(ucq, inverted):
    """The data guard of an inversion: a violates it when an edge S(u, v) of an inverted property S joins two
    individuals that a links to, through the link atoms L(a, u) and L'(a, v) of the CQs with an S atom. For one link
    and one inverted property this is L(a,u) L(a,v) S(u,v); in general the violators are the union over the pairs of
    links and the inverted properties, since the star plan stays exact for a exactly when every S edge between two
    linked individuals is absent (Proposition prop:guard, one inverted property at a time)."""
    links = set()
    for cq in ucq:
        for s_atom in [a for a in cq if a[0] in inverted and all(is_var(t) for t in a[1])]:
            for a in cq:
                if a is s_atom or '#a' not in a[1]: continue
                shared = set(a[1]) & set(s_atom[1])
                if shared: links.add((a[0], 'out' if a[1][0] == '#a' else 'in'))
    if not links or not inverted:
        raise Unsupported(f'guard: links {links}, inverted {inverted}')

    def la(link, direction, u):
        return f'?a :{link} {u}' if direction == 'out' else f'{u} :{link} ?a'
    patterns = []
    for (l1, d1), (l2, d2) in itertools.product(sorted(links), repeat=2):
        for inv in sorted(inverted):
            patterns.append(dict(link_u=l1, direction_u=d1, link_v=l2, direction_v=d2, inv=inv))
    union = ' UNION '.join('{ ' + f'{la(p["link_u"], p["direction_u"], "?u")} . {la(p["link_v"], p["direction_v"], "?v")} '
                           f'. ?u :{p["inv"]} ?v' + ' }' for p in patterns)
    select = f'{PREFIXES}SELECT DISTINCT ?a WHERE {{ {union} }}\n' if len(patterns) > 1 else \
        f'{PREFIXES}SELECT DISTINCT ?a WHERE {{ {la(patterns[0]["link_u"], patterns[0]["direction_u"], "?u")} . ' \
        f'{la(patterns[0]["link_v"], patterns[0]["direction_v"], "?v")} . ?u :{patterns[0]["inv"]} ?v }}\n'
    link, direction = sorted(links)[0]
    return dict(link=','.join(l for l, _ in sorted(links)), direction=direction, inv=','.join(sorted(inverted)),
                patterns=patterns, violators=select)


def plan_json(node):
    """A lifted plan as JSON, for the direct evaluator on the Java side (org.probmat.plan.LiftedPlans)."""
    if node is None: return None
    k = node[0]
    atom = lambda a: [a[0], list(a[1])]
    if k == 'const': return {'k': 'const', 'v': node[1]}
    if k == 'fact': return {'k': 'fact', 'atom': atom(node[1])}
    if k in ('or', 'and'): return {'k': k, 'c': [plan_json(c) for c in node[1]]}
    if k == 'sum': return {'k': 'sum', 'c': [[coef, plan_json(c)] for coef, c in node[1]]}
    if k == 'shannon': return {'k': 'shannon', 'atom': atom(node[1]), 'hi': plan_json(node[2]), 'lo': plan_json(node[3])}
    if k == 'project':
        return {'k': 'project', 'd': node[1], 'anchors': [[atom(a) for a in anc] for anc in node[2]],
                'c': plan_json(node[3])}
    raise ValueError(k)


def ucq_json(ucq):
    """A UCQ as a list of CQs, each a sorted list of atoms [relation, terms]."""
    if ucq is None: return None
    return [[[p_, list(args)] for p_, args in sorted(cq)] for cq in ucq]


def compile_plan(r, plan_kind, arity, U, out_dir, info, compiled, rewritings=None):
    """The SPARQL query (and the guard) of a safe or guarded relation; raises Unsupported for a shape outside the class.
    rewritings, if given, keeps the rewriting and its status by relation for later steps."""
    ucq, st = U.unfold(r, arity[r], **CAPS)
    if rewritings is not None: rewritings[r] = (ucq, st)
    assert st == 'bounded', (r, st)
    comp = Compiler(guarded=plan_kind == 'guarded')
    plan = comp.compile(ucq, ['#a'] if arity[r] == 1 else ['#a', '#c'])
    ucq_eq = plan_eq = None
    if arity[r] == 2:
        ucq_eq = PL.minimize([frozenset((p, tuple('#a' if t == '#c' else t for t in args)) for p, args in c)
                              for c in ucq])
        plan_eq = Compiler(guarded=plan_kind == 'guarded').compile(ucq_eq, ['#a'])
    q = Renderer().query(ucq, plan, arity[r], ucq_eq, plan_eq)
    with open(os.path.join(out_dir, f'{r}.plan.json'), 'w') as fh:
        json.dump(dict(plan=plan_json(plan), plan_eq=plan_json(plan_eq), ucq=ucq_json(ucq), ucq_eq=ucq_json(ucq_eq)),
                  fh, sort_keys=True)
    info['plan_file'] = f'{r}.plan.json'
    with open(os.path.join(out_dir, f'{r}.rq'), 'w') as fh: fh.write(q)
    info['query'] = f'{r}.rq'
    if plan_kind == 'safe' and all(len(c) == 1 for c in ucq):
        info['atoms'] = sorted([p_, list(args)] for c in ucq for p_, args in c)
    if plan_kind == 'guarded':
        inverted = set()

        def walk(n):
            if n[0] == 'project': inverted.update(n[4]); walk(n[3])
            elif n[0] in ('or', 'and'): [walk(c) for c in n[1]]
            elif n[0] == 'sum': [walk(c) for _, c in n[1]]
            elif n[0] == 'shannon': walk(n[2]); walk(n[3])
        walk(plan)
        if plan_eq is not None: walk(plan_eq)
        info['guard'] = guard_of(ucq, inverted)
    compiled[r] = (plan, plan_eq)


# ---------------------------------------------------------------- bottom: groups without unfolding its rewriting
class BottomChase:
    """Whether a CQ entails bottom, by forward chaining with all rules over its canonical database (each term of the CQ
    an individual). The rewriting of bottom is complete, so some CQ of it maps into a CQ c exactly when c entails
    bottom: this decides what the homomorphisms from the unfolded UCQ of bottom decide, without that UCQ.
    Constants in the bodies of bottom rules are variables here, as in that unfolding (which prefixes every term of a
    bottom body with '?'). Results are kept by the canonical form of the CQ."""

    def __init__(self, rules):
        self.rules = []
        self.by_pred = defaultdict(list)
        for body, head in rules:
            if head[0] == BOT:
                body = [(p, tuple('%' + t if t.startswith('#') else t for t in args)) for p, args in body]
            self.rules.append((list(body), head))
        for k, (body, head) in enumerate(self.rules):
            for i, (p, _) in enumerate(body): self.by_pred[p].append((k, i))
        self.memo = {}

    @staticmethod
    def _match(pattern, terms, env):
        env = dict(env)
        for t, v in zip(pattern, terms):
            if t.startswith('#'):
                if t != v: return None
            elif env.setdefault(t, v) != v: return None
        return env

    def _joins(self, body, skip, env, by_p, i=0):
        if i == len(body):
            yield env
            return
        if i == skip:
            yield from self._joins(body, skip, env, by_p, i + 1)
            return
        p, pattern = body[i]
        for terms in list(by_p.get(p, ())):
            if len(terms) != len(pattern): continue
            e = self._match(pattern, terms, env)
            if e is not None: yield from self._joins(body, skip, e, by_p, i + 1)

    def bottom(self, cq):
        key = PL.canon(cq)
        hit = self.memo.get(key)
        if hit is not None: return hit
        facts, by_p, agenda = set(), defaultdict(set), []

        def add(f):
            if f not in facts:
                facts.add(f); by_p[f[0]].add(f[1]); agenda.append(f)
        for a in cq: add(a)
        out = False
        while agenda and not out:
            p, terms = agenda.pop()
            for k, i in self.by_pred.get(p, ()):
                body, head = self.rules[k]
                if len(body[i][1]) != len(terms): continue
                env = self._match(body[i][1], terms, {})
                if env is None: continue
                for e in self._joins(body, i, env, by_p):
                    if head[0] == BOT:
                        out = True
                        break
                    if all(t.startswith('#') or t in e for t in head[1]):
                        add((head[0], tuple(t if t.startswith('#') else e[t] for t in head[1])))
                if out: break
        self.memo[key] = out
        return out


def directed(cq):
    """The directed relation of a one-atom CQ of the rewriting of a class C(#a): ('C', D) for D(#a), ('+', R) for
    R(#a, ?u) and ('-', R) for R(?u, #a); None for any other CQ (several atoms, a constant, R(#a, #a))."""
    if len(cq) != 1: return None
    (p, args), = cq
    if args == ('#a',): return ('C', p)
    if len(args) == 2 and args[0] == '#a' and is_var(args[1]): return ('+', p)
    if len(args) == 2 and args[1] == '#a' and is_var(args[0]): return ('-', p)
    return None


def cq_safety(cq):
    """T.ucq_safety for one CQ, split into its parts: whether the CQ is hierarchical, and the orientations of its binary
    relations (+1: the first argument is the more general variable, -1: the second)."""
    atoms = list(cq)
    at = defaultdict(set)
    for i, (p, args) in enumerate(atoms):
        for t in args:
            if is_var(t): at[t].add(i)
    hierarchical = all(a <= b or b <= a or not (a & b)
                       for a, b in itertools.combinations([at[u] for u in at], 2))
    orient = defaultdict(set)
    for p, args in atoms:
        if len(args) == 2 and args[0] != args[1] and all(is_var(t) for t in args):
            a, b = at[args[0]], at[args[1]]
            if a > b: orient[p].add(1)
            elif b > a: orient[p].add(-1)
    return hierarchical, orient


def bottom_groups(rules, U, rewriting, reach):
    """The groups of bottom, computed without enumerating the rewriting Q of bottom.

    Definition: unfold the bottom rule bodies into the minimal UCQ Q; a group is a connected component of the
    CQs of Q linked by a shared relation; its relations are those of its CQs; it is safe when T.ucq_safety finds every
    CQ hierarchical and no binary relation in both orientations; its bottom rules are those whose body has one of its
    relations. Q is the union over the bottom rules of their minimal rewritings, minimized: a CQ of a rewriting is in
    Q exactly when no other CQ that entails bottom maps into it. Here the CQs of Q come from three sources:
      * killed relations: R is killed when its single atom R(u[,v]) entails bottom (BottomChase). That atom is a CQ of
        Q and absorbs every other CQ with an R atom, so R forms a group of its own;
      * disjointness rules A(x) & B(x) -> bottom whose classes have bounded rewritings of single atoms only, that is,
        sets W_A, W_B of nodes of the signed derivation graph (directed relations: D(x), R(x, _) or R(_, x)), and
        that depend on no rule with a constant in its head. Their CQs are the stars a(x) & b(x), a in W_A, b in W_B.
        Such a two-atom star has no generalization but its single atoms (a split of x falls apart into them), so it
        is in Q exactly when a != b and neither relation is killed; if a = b it is the atom a, whose relation is then
        killed. The rule thus links all relations of W_A and W_B that are not killed, provided both sides keep one,
        and contributes the orientation of each R(x, _) (+1) and R(_, x) (-1) among them. This takes |W_A| + |W_B|
        steps, not |W_A| * |W_B| CQs;
      * every other bottom rule, and every killed relation (whose rewriting can hold CQs of several atoms without a
        killed relation), is unfolded on its own within BOTTOM_CAPS. A new CQ is dropped when a CQ known to be in the
        rewriting of bottom maps into it: the atom of a killed relation, a star of a disjointness rule above (a term t
        of the CQ with an atom matching a and one matching b at t), or a CQ of another rule already unfolded. Their
        expansions are then absorbed as well, as in the complete unfolding, which drops CQs absorbed by the CQs of all
        bottom rules. Rules that hit a cap are tried again while that pool grows. The CQs of these rules are
        minimized together, and those absorbed by a killed atom or a star are dropped.
    A bottom rule whose rewriting does not end within the caps is coarsened: all relations it depends on are linked
    into one group, marked unsafe and coarse. Coarsening only merges groups and makes them unsafe, which is sound:
    the engine conditions on bottom from its lineage, by group, and a relation touches a merged group whenever it
    touched a part of it. A bottom rule whose body meets several groups (or none) merges them with its relations the
    same way.
    Returns (groups, chase, notes): notes is empty when the groups are exact."""
    bot_rules = [i for i, (b, h) in enumerate(rules) if h[0] == BOT]
    if not bot_rules: return [], None, []
    dependencies = set().union(*(reach(p) for i in bot_rules for p, _ in rules[i][0]))
    if any(is_const(t) for b, h in rules if h[0] == BOT or h[0] in dependencies
           for _, args in b + [h] for t in args):
        # Parameterized rewritings do not cover fixed constants; keep all bottom proofs in one group.
        group = dict(id='G1', relations=sorted(dependencies), safe=False, bot_rules=bot_rules, coarse=True)
        return [group], None, ['bottom depends on rules with constants; using lineage in one unsafe group']
    chase = BottomChase(rules)
    arity_of = {}
    for body, head in rules:
        for p, args in body + [head]:
            if p != BOT: arity_of[p] = len(args)
    body_syms = {i: {a[0] for a in rules[i][0]} for i in bot_rules}
    killed_memo = {}

    def killed(p):
        if p not in killed_memo:
            killed_memo[p] = chase.bottom(frozenset([(p, tuple(f'?{k}' for k in range(arity_of[p])))]))
        return killed_memo[p]
    candidates = set()
    for i in bot_rules:
        for p in body_syms[i]: candidates |= reach(p)
    K = {p for p in candidates if p in arity_of and killed(p)}

    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x

    def link(syms):
        syms = list(syms)
        for s in syms[1:]: parent[find(s)] = find(syms[0])
        if syms: find(syms[0])
    orient = defaultdict(set)
    nonhier, coarse_syms, notes = set(), set(), []
    for p in K: link([p])

    # disjointness rules over bounded rewritings of single atoms. The stars are all CQs of such a rule only if no rule
    # that the rule depends on has a constant in its head: such a head can bind x, which the rewriting of A(#a) misses
    const_heads = {h[0] for b, h in rules if h[0] != BOT and any(t.startswith('#') for t in h[1])}
    s2, explicit = {}, []
    for i in bot_rules:
        body = rules[i][0]
        if len(body) == 2 and all(len(a[1]) == 1 for a in body) and body[0][1] == body[1][1] \
                and body[0][0] != body[1][0] and not any(reach(p) & const_heads for p, _ in body):
            sides = []
            for p, _ in body:
                ucq, st = rewriting(p, 1)
                ds = [directed(c) for c in ucq] if st == 'bounded' else [None]
                sides.append(None if None in ds else set(ds))
            if None not in sides:
                s2[i] = sides
                continue
        explicit.append(i)
    side_of = defaultdict(list)
    for i, (wa, wb) in s2.items():
        for d in wa: side_of[d].append((i, 0))
        for d in wb: side_of[d].append((i, 1))
        a2 = [d for d in wa if d[1] not in K]
        b2 = [d for d in wb if d[1] not in K]
        if a2 and b2:
            link({d[1] for d in a2 + b2})
            for kind, p in a2 + b2:
                if kind != 'C': orient[p].add(1 if kind == '+' else -1)

    def star_maps_into(cq):
        at = defaultdict(set)
        for p, args in cq:
            if len(args) == 1: at[args[0]].add(('C', p))
            elif len(args) == 2:
                at[args[0]].add(('+', p)); at[args[1]].add(('-', p))
        for ds in at.values():
            hit = defaultdict(lambda: (set(), set()))
            for d in ds:
                for i, side in side_of.get(d, ()): hit[i][side].add(d)
            if any(a and b and (len(a | b) > 1) for a, b in hit.values()): return True
        return False

    # every other rule and every killed relation, unfolded on its own; pool holds the CQs of those already unfolded
    pool = [[], {}]

    def known(nc, steps=None):
        if any(p in K for p, _ in nc) or star_maps_into(nc): return True
        return bool(pool[0]) and PL.absorbed(nc, pool[0], pool[1], steps)

    def start_of(i):
        if isinstance(i, str): return frozenset([(i, tuple(f'?{k}' for k in range(arity_of[i])))])
        return frozenset((rr, tuple('?' + v for v in a)) for rr, a in rules[i][0])
    E, coarse_rules, todo = [], {}, list(explicit) + sorted(K)
    spent, added, seen = 0, [], {}

    def scope(i):
        out = set()
        for p in (body_syms[i] if isinstance(i, int) else {i}): out |= reach(p)
        return out
    while todo:
        failed = []
        for i in todo:
            # a retry only differs from the last attempt if a CQ added to the pool since can map into the rule's CQs
            if i in seen and not any({p for p, _ in c} <= scope(i) for c in added[seen[i]:]):
                failed.append(i)
                continue
            seen[i] = len(added)
            left = BOTTOM_TOTAL_STEPS - spent
            if left <= 0:
                failed.append(i); coarse_rules[i] = 'spent'
                continue
            stats = {}
            ucq, st = U.unfold_query(PL.minimize([PL.core(start_of(i))]), prune=known, stats=stats,
                                     **dict(BOTTOM_CAPS, steps=min(BOTTOM_CAPS['steps'], left)))
            spent += stats['budget'].n
            if st == 'bounded':
                E.extend(ucq)
                added.extend(ucq)
                pool[0] = PL.minimize(pool[0] + ucq)
                pool[1] = PL.pred_index(pool[0])
            else:
                failed.append(i); coarse_rules[i] = st
        if len(failed) == len(todo): break
        todo = failed
    for i in list(coarse_rules):
        if i not in todo: coarse_rules.pop(i)
    for cq in PL.minimize(E):
        if any(p in K for p, _ in cq) or star_maps_into(cq): continue
        link({p for p, _ in cq})
        h, o = cq_safety(cq)
        if not h: nonhier |= {p for p, _ in cq}
        for p, s in o.items(): orient[p] |= s
    for i, st in sorted(coarse_rules.items(), key=lambda x: (isinstance(x[0], str), str(x[0]))):
        syms = set()
        for p in (body_syms[i] if isinstance(i, int) else {i}): syms |= reach(p)
        link(syms)
        coarse_syms |= syms
        what = f'bottom rule {i}' if isinstance(i, int) else f'the killed relation {i}'
        why = 'not unfolded, the steps of the bottom analysis are spent' if st == 'spent' else \
            f'its rewriting is {st} within the caps'
        notes.append(f'{what}: {why}; the relations it depends on form one unsafe group')

    while True:
        comps = defaultdict(set)
        for s in list(parent): comps[find(s)].add(s)
        comp_of = {s: root for root, ss in comps.items() for s in ss}
        bad = False
        for i in bot_rules:
            hit = {comp_of[p] for p in body_syms[i] if p in comp_of}
            if len(hit) == 1: continue
            bad = True
            syms = set(body_syms[i]) | {s for root in hit for s in comps[root]}
            link(syms)
            coarse_syms |= syms
            notes.append(f'bottom rule {i}: its body meets {len(hit)} groups; they are merged with its relations')
        if not bad: break
    groups = []
    for k, rel in enumerate(sorted(sorted(ss) for ss in comps.values())):
        rs = set(rel)
        coarse = bool(rs & coarse_syms)
        safe = not coarse and not (rs & nonhier) and not any(len(orient[p]) > 1 for p in rel)
        g = dict(id=f'G{k + 1}', relations=rel, safe=safe, bot_rules=[i for i in bot_rules if body_syms[i] & rs])
        if coarse: g['coarse'] = True
        groups.append(g)
    return groups, chase, notes


class PlanCheckError(ValueError):
    pass


def build_family(fam_dir, out_dir, check):
    name = os.path.basename(fam_dir.rstrip('/'))
    ttl = os.path.join(fam_dir, 'tbox.ttl')
    if not os.path.isfile(ttl):
        raise ValueError(f'TBox is required: {ttl}')
    onto, _ = T.from_owl(ttl, name)
    incomplete = {k: v for k, v in onto.axioms.items()
                  if not k.startswith('translated:')}
    if incomplete:
        raise ValueError(f'TBox contains unsupported or partially translated axioms: {incomplete}')
    rules = [([(local(p), a) for p, a in b], (local(h[0]), h[1])) for b, h in onto.rules]
    if any(p != BOT and not p.startswith(EX) for b, h in onto.rules for p, _ in b + [h]):
        raise ValueError(f'The Python reference planner requires relation IRIs in {EX}')
    plans = _build_rules(rules, onto, name, fam_dir, out_dir, check)
    with open(os.path.join(out_dir, 'rules.json'), 'w', encoding='utf-8') as fh:
        json.dump([dict(body=b, head=h) for b, h in rules], fh, indent=1)
    with open(os.path.join(out_dir, 'rules.jena'), 'w', encoding='utf-8') as fh:
        fh.write(jena_rules(rules))
    return plans


def jena_rules(rules):
    def atom(a):
        relation, args = a
        if relation == BOT:
            return f'(<{EX}_bot> <{EX}_bot> <{EX}_bot>)'
        iri = relation if ':' in relation else EX + relation
        terms = ['<' + t[1:] + '>' if t.startswith('#') else '?' + t for t in args]
        if len(terms) == 1:
            return f'({terms[0]} <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <{iri}>)'
        return f'({terms[0]} <{iri}> {terms[1]})'
    return ''.join(f'[r{i}: {" ".join(atom(a) for a in b)} -> {atom(h)}]\n'
                   for i, (b, h) in enumerate(rules))


def _build_rules(rules, onto, name, fam_dir, out_dir, check):
    """Internal compiler entry for rule-level regression fixtures."""
    levels = {local(k): v for k, v in T.classify_relations(onto, **CAPS).items()}
    arity = {}
    for body, head in rules:
        for rel, args in body + [head]:
            if rel != BOT: arity[rel] = len(args)
    dep = defaultdict(set)
    for body, head in rules:
        if head[0] != BOT:
            dep[head[0]].update(p for p, _ in body)

    def reach(r):
        seen, st = {r}, [r]
        while st:
            for v in dep[st.pop()]:
                if v not in seen: seen.add(v); st.append(v)
        return seen

    constant_heads = {h[0] for b, h in rules if h[0] != BOT
                      and any(is_const(t) for _, args in b + [h] for t in args)}
    constant_dependent = {r for r in arity if reach(r) & constant_heads} if constant_heads else set()
    transitive = {h[0] for b, h in rules if len(b) == 2 and len(h[1]) == 2 and b[0][0] == b[1][0] == h[0]
                  and b[0][1][1] == b[1][1][0] and h[1] == (b[0][1][0], b[1][1][1])}
    symmetric = {h[0] for b, h in rules if len(b) == 1 and len(h[1]) == 2 and b[0][0] == h[0]
                 and h[1] == (b[0][1][1], b[0][1][0])}
    U = T.Unfolder(rules)
    os.makedirs(out_dir, exist_ok=True)
    rels = {}
    compiled = {}
    rewritings = {}
    for r in sorted(arity):
        level = levels[r][0]
        plan_kind = {'L0': 'safe', 'L1-safe': 'safe', 'L1-inversion': 'guarded', 'L1-nonhier': 'lineage'}.get(level)
        if level == 'L2': plan_kind = 'closure' if r in transitive else 'lineage'
        fallback = None
        if level == 'L1-undetermined':
            plan_kind, fallback = 'lineage', 'level L1-undetermined (the unfolding hit a cap): lineage plan'
        if r in constant_dependent and plan_kind != 'closure':
            plan_kind, fallback = 'lineage', 'the relation depends on a rule with constants: lineage plan'
        if plan_kind is None: raise Unsupported(f'{name}/{r}: level {level}')
        info = dict(arity=arity[r], plan=plan_kind, level=level, transitive=r in transitive, symmetric=r in symmetric)
        if fallback: info['fallback'] = fallback
        if plan_kind in ('safe', 'guarded'):
            try:
                compile_plan(r, plan_kind, arity, U, out_dir, info, compiled, rewritings)
            except (Unsupported, AssertionError) as e:
                info['plan'] = 'lineage'
                info['fallback'] = f'{plan_kind} plan not compiled: {e}'
                info.pop('query', None)
                info.pop('plan_file', None)
                info.pop('guard', None)
                compiled.pop(r, None)
        rels[r] = info

    def rewriting(r, ar):
        if r not in rewritings: rewritings[r] = U.unfold(r, ar, **CAPS)
        return rewritings[r]
    bot_rules = [i for i, (b, h) in enumerate(rules) if h[0] == BOT]
    groups, chase, notes = bottom_groups(rules, U, rewriting, reach)
    group_sets = [(g['id'], set(g['relations'])) for g in groups]
    # A killed relation is unsatisfiable: its single atom entails bottom, so Pr(f | cons) = 0. Dropping the CQs that
    # entail bottom before the touched groups leaves Pr(f and cons) unchanged, but Pr(f | cons) is then the
    # probability of the remaining CQs, not Pr(f): a relation with such CQs (or, without a finite rewriting, one that
    # depends on a killed relation) must retain lineage conditioning even when its touched groups are empty at runtime.
    killed = {r for r, info in rels.items()
              if chase is not None and chase.bottom(frozenset([(r, tuple(f'?{k}' for k in range(info['arity'])))]))}
    for r, info in rels.items():
        if r not in constant_dependent and (info['plan'] in ('safe', 'guarded') or levels[r][0] == 'L1-nonhier'):
            ucq, st = rewriting(r, info['arity'])
            keep = [c for c in ucq if chase is None or not chase.bottom(c)]
            syms = {a[0] for c in keep for a in c}
            through_bottom = len(ucq) - len(keep)
            if through_bottom:
                info['bottom_cqs'] = through_bottom
        else:
            syms = reach(r)
            through_bottom = len(syms & killed - {r})
        info['touched_groups'] = [gid for gid, rs in group_sets if rs & syms]
        if r in killed:
            info['unsatisfiable'] = True
        elif through_bottom:
            info['condition_on_lineage'] = True

    record_plans = set()
    for r, info in rels.items():
        if info['plan'] in ('lineage', 'guarded', 'closure'):
            record_plans |= reach(r)
    record_plans = sorted(x for x in record_plans if x in rels)
    lazy = set()
    for r, info in rels.items():
        if info['plan'] in ('lineage', 'closure'):
            lazy |= reach(r)
    record_plans_lazy = sorted(x for x in lazy if x in rels)
    record = set(record_plans)
    for r, info in rels.items():
        if info['touched_groups'] or info.get('condition_on_lineage'):
            record |= reach(r)
    record |= {a[0] for i in bot_rules for a in rules[i][0]}
    for i in bot_rules:
        for a in rules[i][0]: record |= reach(a[0])
    record = sorted(x for x in record if x in rels)
    plans = dict(family=name, namespace=EX, relations=rels, groups=groups, bot_rules=bot_rules,
                 record=record, record_plans=record_plans, record_plans_lazy_guarded=record_plans_lazy,
                 record_bottom=bool(bot_rules))
    if notes:
        plans['bottom_groups'] = 'coarse: ' + '; '.join(notes)
    with open(os.path.join(out_dir, 'plans.json'), 'w') as fh:
        json.dump(plans, fh, indent=1, sort_keys=True)
    if check:
        bad = check_family(fam_dir, rels, compiled)
        if bad:
            raise PlanCheckError(f'{name}: {bad} plan values differ from truth.json')
    return plans


def check_family(fam_dir, rels, compiled):
    bad = 0; n = 0
    for inst in sorted(os.listdir(fam_dir)):
        tp = os.path.join(fam_dir, inst, 'truth.json')
        if not os.path.exists(tp): continue
        with open(tp, encoding='utf-8') as fh:
            t = json.load(fh)
        prob = {(a['fact'][0], tuple(a['fact'][1:])): Fraction(a['prob']) for a in t['abox']}
        indiv = sorted({x for a in t['abox'] for x in a['fact'][1:]})
        guard_viol = {k: set(v) for k, v in t.get('guard_violations', {}).items()}
        for f in t['facts']:
            r = f['fact'][0]
            if r not in compiled: continue
            if rels[r]['plan'] == 'guarded' and f['fact'][1] in guard_viol.get(r, set()): continue
            env = {'#a': f['fact'][1]}
            plan, plan_eq = compiled[r]
            if len(f['fact']) == 3 and f['fact'][2] != f['fact'][1]: env['#c'] = f['fact'][2]
            elif len(f['fact']) == 3: plan = plan_eq
            got = evaluate(plan, env, prob, indiv)
            n += 1
            if got != Fraction(f['pr']):
                bad += 1
                print(f'  MISMATCH {os.path.basename(fam_dir)}/{inst} {f["fact"]}: plan {got} truth {f["pr"]}')
    print(f'{os.path.basename(fam_dir)}: {n - bad}/{n} plan values agree with truth.json')
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('data'); ap.add_argument('out'); ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    failures = []
    for fam in sorted(os.listdir(a.data)):
        fd = os.path.join(a.data, fam)
        if os.path.isdir(fd):
            try:
                build_family(fd, os.path.join(a.out, fam), a.check)
            except (PlanCheckError, ValueError) as error:
                failures.append(str(error))
    if failures:
        raise SystemExit('\n'.join(failures))


if __name__ == '__main__':
    main()
