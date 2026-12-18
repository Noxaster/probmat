#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Build the ProbMat small synthetic dataset (data/) and check it
===============================================================
For each family:
  (1) write the TBox (tbox.ttl) and the rules (rules.jena, rules.json);
  (2) translate tbox.ttl into rules a second time, independently, with probmat_tbox_lib.from_owl, and require
      the two rule sets to agree rule by rule;
  (3) classify every relation with probmat_tbox_lib.classify_relations, map the level to a plan, and require the
      plan expected in families.py;
  (4) unfold ⊥, split it into groups by shared relation symbols, decide the safety of every group, require the
      expected groups, and compute the groups that each relation touches;
  (5) for every instance: solve it exactly with oracle.solve, write abox.ttl, facts.tsv, materialization.nt and
      truth.json, verify the checks, and assign the coverage tags.
Finally write data/manifest.json and data/coverage.json, and require every coverage tag to occur at least once.
Usage: python3 build.py
"""
import os, sys
if os.environ.get('PYTHONHASHSEED') != '0':
    os.execvpe(sys.executable, [sys.executable] + sys.argv, {**os.environ, 'PYTHONHASHSEED': '0'})
import itertools, json, random, shutil, time
from collections import defaultdict
from fractions import Fraction as F

import rdflib
from rdflib import BNode, Literal, URIRef
from rdflib.collection import Collection
from rdflib.namespace import OWL, RDF, RDFS, XSD

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import families as FAM
import oracle as O
import probmat_tbox_lib as T

EX = 'http://ex.org/o#'
PM = 'http://ex.org/probmat#'
EXN = rdflib.Namespace(EX)
BOT = FAM.BOT
DATA = os.path.join(HERE, 'data')
TENTHS = [f'0.{k}' for k in range(1, 10)]
REQUIRED_TAGS = [
    'plan:safe', 'plan:guarded', 'plan:lineage', 'plan:closure',
    'guard-holds', 'guard-fails',
    'non-read-once:guarded', 'non-read-once:lineage', 'non-read-once:closure', 'bot-non-read-once',
    'asserted-and-derived', 'certain-facts', 'asserted-self-loop', 'closure-self-pair', 'derivation-cycle',
    'consistent-abox', 'inconsistent-abox', 'pr-cons-zero',
    'cond:untouched', 'cond:safe-groups', 'cond:unsafe-group']


# ---------------------------------------------------------------- output: TBox, rules, ABox
def ce_node(g, ce):
    if isinstance(ce, str): return OWL.Thing if ce == 'Thing' else EXN[ce]
    k, b = ce[0], BNode()
    if k in ('some', 'all'):
        g.add((b, RDF.type, OWL.Restriction)); g.add((b, OWL.onProperty, EXN[ce[1]]))
        g.add((b, OWL.someValuesFrom if k == 'some' else OWL.allValuesFrom, ce_node(g, ce[2])))
    elif k in ('and', 'or'):
        g.add((b, RDF.type, OWL.Class)); lst = BNode()
        Collection(g, lst, [ce_node(g, c) for c in ce[1]])
        g.add((b, OWL.intersectionOf if k == 'and' else OWL.unionOf, lst))
    elif k == 'not':
        g.add((b, RDF.type, OWL.Class)); g.add((b, OWL.complementOf, ce_node(g, ce[1])))
    elif k == 'max0':
        g.add((b, RDF.type, OWL.Restriction)); g.add((b, OWL.onProperty, EXN[ce[1]]))
        g.add((b, OWL.maxCardinality, Literal(0, datatype=XSD.nonNegativeInteger)))
    return b


def tbox_graph(fam):
    g = rdflib.Graph(); g.bind('', EXN); g.bind('owl', OWL)
    g.add((URIRef(f'http://ex.org/o/{fam["name"]}'), RDF.type, OWL.Ontology))
    cls, props = FAM.signature(fam['axioms'])
    for c in sorted(cls): g.add((EXN[c], RDF.type, OWL.Class))
    for p in sorted(props): g.add((EXN[p], RDF.type, OWL.ObjectProperty))
    ptype = dict(sym=OWL.SymmetricProperty, trans=OWL.TransitiveProperty, asym=OWL.AsymmetricProperty,
                 irr=OWL.IrreflexiveProperty)
    for ax in fam['axioms']:
        k = ax[0]
        if k == 'sub': g.add((ce_node(g, ax[1]), RDFS.subClassOf, ce_node(g, ax[2])))
        elif k == 'disj': g.add((ce_node(g, ax[1]), OWL.disjointWith, ce_node(g, ax[2])))
        elif k == 'subprop': g.add((EXN[ax[1]], RDFS.subPropertyOf, EXN[ax[2]]))
        elif k == 'inv': g.add((EXN[ax[1]], OWL.inverseOf, EXN[ax[2]]))
        elif k == 'pdisj': g.add((EXN[ax[1]], OWL.propertyDisjointWith, EXN[ax[2]]))
        elif k == 'dom': g.add((EXN[ax[1]], RDFS.domain, EXN[ax[2]]))
        elif k == 'rng': g.add((EXN[ax[1]], RDFS.range, EXN[ax[2]]))
        elif k in ptype: g.add((EXN[ax[1]], RDF.type, ptype[k]))
        elif k == 'chain':
            lst = BNode(); Collection(g, lst, [EXN[r] for r in ax[1]])
            g.add((EXN[ax[2]], OWL.propertyChainAxiom, lst))
    return g


def jena_atom(a):
    rel, args = a
    if rel == BOT: return f'(<{EX}_bot> <{EX}_bot> <{EX}_bot>)'
    if len(args) == 1: return f'(?{args[0]} <{RDF.type}> <{EX}{rel}>)'
    return f'(?{args[0]} <{EX}{rel}> ?{args[1]})'


def jena_rules(rules):
    return ''.join(f'[r{i + 1}: {" ".join(jena_atom(a) for a in body)} -> {jena_atom(head)}]\n'
                   for i, (body, head) in enumerate(rules))


def turtle_term(fact):
    rel, args = fact
    if rel == BOT: return ':_bot :_bot :_bot'
    if len(args) == 1: return f':{args[0]} rdf:type :{rel}'
    return f':{args[0]} :{rel} :{args[1]}'


def probability_literal(p):
    if not 0 < p <= 1:
        raise ValueError(f'probability outside (0, 1]: {p}')
    value = float(p)
    if value == 0 or (value == 1 and p != 1):
        raise ValueError(f'probability {p} rounds to {value} in double precision')
    return str(value)


def abox_ttl(abox):
    lines = [f'@prefix : <{EX}> .', f'@prefix pm: <{PM}> .', f'@prefix rdf: <{RDF}> .', '']
    for f, p in abox:
        t = turtle_term(f)
        lines += [f'{t} .', f'<< {t} >> pm:prob {probability_literal(p)} .']
    return '\n'.join(lines) + '\n'


def nt_term(fact):
    rel, args = fact
    if rel == BOT: return f'<{EX}_bot> <{EX}_bot> <{EX}_bot>'
    if len(args) == 1: return f'<{EX}{args[0]}> <{RDF.type}> <{EX}{rel}>'
    return f'<{EX}{args[0]}> <{EX}{rel}> <{EX}{args[1]}>'


def fact_json(f):
    return [f[0], *f[1]]


def frac(x):
    return None if x is None else (str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}')


# ---------------------------------------------------------------- checks: two rule sets, classification, groups of ⊥
def canon_rule(rule):
    body, head = rule
    best = None
    for perm in itertools.permutations(body):
        ren = {}
        def r(v): return ren.setdefault(v, f'v{len(ren)}')
        h = (head[0], tuple(r(v) for v in head[1]))
        b = tuple((rel, tuple(r(v) for v in args)) for rel, args in perm)
        cand = repr((h, tuple(sorted(b))))
        if best is None or cand < best: best = cand
    return best


def local(iri):
    return iri[len(EX):] if iri.startswith(EX) else iri


def plan_from_level(rel, level, transitive):
    if level in ('L0', 'L1-safe'): return 'safe'
    if level == 'L1-inversion': return 'guarded'
    if level == 'L1-nonhier': return 'lineage'
    if level == 'L2': return 'closure' if rel in transitive else 'lineage'
    return 'undetermined'


def unfold_from(U, start, max_depth=40):
    L = T._plangen()
    ucq = L.minimize([L.core(c) for c in start]); frontier = list(ucq)
    for _ in range(max_depth):
        new = []
        for cq in frontier:
            for atom in cq:
                if atom[0] not in U.byhead: continue
                for nc in U.expand(cq, atom):
                    nc = L.core(nc)
                    if any(L.hom(d, nc) for d in ucq): continue
                    new.append(nc)
        if not new: return ucq, True
        merged = L.minimize(ucq + new); old = set(ucq)
        frontier = [c for c in merged if c not in old]; ucq = merged
        if not frontier: return ucq, True
    return ucq, False


def show_cq(cq):
    return ' ∧ '.join(f"{p}({','.join(t.lstrip('#') for t in args)})" for p, args in sorted(cq))


def analyse_family(fam, rules, ttl_path):
    rep = {}
    onto, _ = T.from_owl(ttl_path, fam['name'])
    mine = sorted(canon_rule((b, h)) for b, h in rules)
    theirs = sorted(canon_rule(([(local(r), a) for r, a in b], (local(h[0]), h[1]))) for b, h in onto.rules)
    if mine != theirs:
        raise SystemExit(f'[{fam["name"]}] the two rule sets differ\nonly in families.py: {sorted(set(mine) - set(theirs))}\n'
                         f'only in from_owl: {sorted(set(theirs) - set(mine))}')
    rep['rules_match_from_owl'] = True

    transitive = {ax[1] for ax in fam['axioms'] if ax[0] == 'trans'}
    levels = {local(k): v for k, v in T.classify_relations(onto).items()}
    rels = sorted(r for r in levels if r not in (BOT, local(T.THING)))
    arity = {}
    for body, head in rules:
        for rel, args in body + [head]:
            if rel != BOT: arity[rel] = len(args)

    U = T.Unfolder(rules)
    start = [frozenset((r, tuple('?' + v for v in a)) for r, a in body) for body, head in rules if head[0] == BOT]
    bot_ucq, bot_finite = unfold_from(U, start) if start else ([], True)
    assert bot_finite, f'[{fam["name"]}] the unfolding of ⊥ did not terminate'
    parent = list(range(len(bot_ucq)))
    def find(i):
        while parent[i] != i: parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for i, j in itertools.combinations(range(len(bot_ucq)), 2):
        if {a[0] for a in bot_ucq[i]} & {a[0] for a in bot_ucq[j]}: parent[find(i)] = find(j)
    comp = defaultdict(list)
    for i in range(len(bot_ucq)): comp[find(i)].append(bot_ucq[i])
    groups = []
    for k, cqs in enumerate(sorted(comp.values(), key=lambda cs: sorted({a[0] for c in cs for a in c}))):
        s, inv = T.ucq_safety(cqs)
        groups.append(dict(id=f'G{k + 1}', relations=sorted({a[0] for c in cqs for a in c}), safe=(s == 'safe'),
                           safety=s, witness=inv, cqs=[show_cq(c) for c in cqs], _cqs=cqs))
    exp = fam['groups'] or []
    got = {(frozenset(g['relations']), g['safe']) for g in groups}
    want = {(frozenset(g['relations']), g['safe']) for g in exp}
    if got != want or len(groups) != len(exp):
        raise SystemExit(f'[{fam["name"]}] the groups of ⊥ differ from the expected ones\ngot {got}\nexpected {want}')

    dep = defaultdict(set)
    for body, head in rules:
        if head[0] != BOT:
            for a in body: dep[head[0]].add(a[0])
    def reach(r):
        seen, st = {r}, [r]
        while st:
            u = st.pop()
            for v in dep[u]:
                if v not in seen: seen.add(v); st.append(v)
        return seen

    L = T._plangen()
    relinfo = {}
    for r in rels:
        level, bits, info = levels[r]
        plan = plan_from_level(r, level, transitive)
        expected = fam['plans'].get(r, 'safe')
        if plan != expected:
            raise SystemExit(f'[{fam["name"]}] {r}: the classifier gives {level} ({plan}), expected {expected}')
        ucq, st = U.unfold(r, arity[r])
        finite = st == 'bounded'
        dropped = 0
        if finite:
            keep = [c for c in ucq if not any(L.hom(b, c) for b in bot_ucq)]
            dropped = len(ucq) - len(keep)
            syms = {a[0] for c in keep for a in c}
        else:
            keep, syms = None, reach(r)
        touched = [g for g in groups if set(g['relations']) & syms]
        if not touched: cond = 'none'
        elif not all(g['safe'] for g in touched): cond = 'unsafe-group'
        elif not finite: cond = 'safe-groups-recursive'
        else:
            s, _ = T.ucq_safety(keep + [c for g in touched for c in g['_cqs']])
            cond = 'safe-groups' if s == 'safe' else 'safe-groups-union-unsafe'
        relinfo[r] = dict(arity=arity[r], plan=plan, classifier_level=level, recursion_bits=bits,
                          inversion_on=[local(x) for x in info] if level == 'L1-inversion' else [],
                          rewriting_finite=finite, rewriting_size=len(ucq) if finite else None,
                          conditioning=cond, touched_groups=[g['id'] for g in touched], dropped_bot_cqs=dropped)
    for r in fam['plans']:
        if r not in relinfo: raise SystemExit(f'[{fam["name"]}] the expected relation {r} is not in the rules')
    for g in groups: g.pop('_cqs')
    rep.update(relations=relinfo, groups=groups)
    return rep


# ---------------------------------------------------------------- instances
def to_fact(t):
    return (t[0], tuple(t[1:]))


def random_instances(fam):
    out = []
    for spec in fam['random']:
        if type(spec['count']) is not int or spec['count'] < 0:
            raise ValueError(f'{fam["name"]}: count must be a nonnegative integer')
        for field in ('n_uncertain', 'n_certain'):
            bounds = spec[field]
            if (not isinstance(bounds, (tuple, list)) or len(bounds) != 2 or any(type(n) is not int or n < 0 for n in bounds)
                    or bounds[0] > bounds[1]):
                raise ValueError(f'{fam["name"]}: invalid {field} range {bounds}')
        cands = list(dict.fromkeys((sch[0], args) for sch in spec['schema']
                    for args in itertools.product(*[spec['pools'][s] for s in sch[1:]])))
        maximum = spec['n_uncertain'][1] + spec['n_certain'][1]
        if maximum > len(cands):
            raise ValueError(f'{fam["name"]}: requested up to {maximum} facts, but only {len(cands)} unique candidates exist')
        for k in range(spec['count']):
            name = f'{spec["prefix"]}-{k + 1}'
            rng = random.Random(f'{fam["name"]}/{name}')
            cs = list(cands); rng.shuffle(cs)
            nu, nc = rng.randint(*spec['n_uncertain']), rng.randint(*spec['n_certain'])
            facts = [(rel,) + args + (rng.choice(TENTHS) if j < nu else '1',)
                     for j, (rel, args) in enumerate(cs[:nu + nc])]
            out.append(FAM.inst(name, facts, note=f'Random instance (seed "{fam["name"]}/{name}").'))
    return out


def tarjan_cycles(nodes, succ):
    idx, low, on, st, out, c = {}, {}, set(), [], [], [0]
    sys.setrecursionlimit(10000)
    def dfs(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in succ.get(v, ()):
            if w not in idx: dfs(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            if len(comp) > 1: out.append(comp)
    for v in nodes:
        if v not in idx: dfs(v)
    return out


def run_instance(fam, rep, rules, spec, outdir):
    abox = [(to_fact(t[:-1]), F(t[-1])) for t in spec['facts']]
    ttl = abox_ttl(abox)
    res = O.solve(rules, abox)
    ids = res['ids']
    rel = rep['relations']
    plan = lambda r: rel[r]['plan'] if r in rel else 'safe'
    M = set(res['facts'])

    # The guard of an inversion fails for a when a links to both ends of an inv edge between two different
    # individuals that is not a certain assertion (a certain shared fact keeps the star plan exact).
    certain = {f for f, p in abox if p == 1}
    viol = {}
    for gd in fam['guards']:
        bad = set()
        by = O.index(M)
        heads = defaultdict(set)
        for a, u in by.get(gd['link'], ()): heads[a].add(u)
        inv = set(by.get(gd['inv'], ()))
        for a, us in heads.items():
            if any((u, v) in inv and u != v and (gd['inv'], (u, v)) not in certain for u in us for v in us):
                bad.add(a)
        viol[gd['relation']] = bad

    succ = defaultdict(set)
    for h, body in res['instances']:
        if h not in body:
            for b in body: succ[h].add(b)
    cycles = tarjan_cycles(sorted(M), succ)

    tags = set()
    tags.add('inconsistent-abox' if res['bot_in_M'] else 'consistent-abox')
    if res['pr_cons'] == 0: tags.add('pr-cons-zero')
    if res['n_certain']: tags.add('certain-facts')
    if cycles: tags.add('derivation-cycle')
    facts_out = []
    for f in sorted(M, key=lambda f: (f[0] != BOT, f)):
        r = res['facts'][f]
        if f[0] == BOT:
            if not r['read_once']: tags.add('bot-non-read-once')
            continue
        p = plan(f[0])
        if r['derived']: tags.add('plan:' + p)
        if not r['read_once']: tags.add('non-read-once:' + p)
        if r['asserted'] and r['derived'] and r['pr'] > r['p_asserted']: tags.add('asserted-and-derived')
        if len(f[1]) == 2 and f[1][0] == f[1][1]:
            if r['asserted']: tags.add('asserted-self-loop')
            elif p == 'closure': tags.add('closure-self-pair')
        guard = None
        if f[0] in viol:
            guard = f[1][0] not in viol[f[0]]
            if r['derived']: tags.add('guard-holds' if guard else 'guard-fails')
        cond = rel[f[0]]['conditioning'] if f[0] in rel else 'none'
        if 0 < res['pr_cons'] < 1:
            if cond == 'none':
                if rel.get(f[0], {}).get('dropped_bot_cqs', 0) == 0:
                    assert r['pr_cond'] == r['pr'], f'{f} touches no group, yet conditioning changes its probability'
                tags.add('cond:untouched')
            elif r['pr_cond'] != r['pr']:
                tags.add('cond:' + ('unsafe-group' if cond == 'unsafe-group' else 'safe-groups'))
        facts_out.append(dict(
            fact=fact_json(f), id=ids.get(f), asserted=r['asserted'], derived=r['derived'],
            p_asserted=frac(r['p_asserted']), plan=p, conditioning=cond, guard_holds=guard,
            pr=frac(r['pr']), pr_float=float(r['pr']),
            pr_cond=frac(r['pr_cond']), pr_cond_float=None if r['pr_cond'] is None else float(r['pr_cond']),
            pr_or_bot=frac(r['pr_or_bot']), read_once=r['read_once'],
            lineage=r['lineage'], lineage_uncertain=r['lineage_uncertain']))

    for kind, fact, want in spec['checks']:
        f = (BOT, ()) if fact == BOT else (None if fact is None else to_fact(fact))
        if kind in ('pr', 'pr_cond', 'pr_cons', 'pr_bot'):
            got = {'pr': lambda: res['facts'][f]['pr'], 'pr_cond': lambda: res['facts'][f]['pr_cond'],
                   'pr_cons': lambda: res['pr_cons'], 'pr_bot': lambda: res['pr_bot']}[kind]()
            want = F(want)
        elif kind == 'read_once': got = res['facts'][f]['read_once']
        elif kind == 'lineage_uncertain':
            got = res['facts'][f]['lineage_uncertain']
            want = sorted(sorted(ids[to_fact(t)] for t in clause) for clause in want)
        elif kind == 'bot_clauses_meet':
            mids = {ids[to_fact(t)] for t in want}
            got = all(set(c) & mids for c in res['facts'][(BOT, ())]['lineage_uncertain'])
            want = True
        else: raise ValueError(kind)
        if got != want:
            raise SystemExit(f'[{fam["name"]}/{spec["name"]}] check {kind} {fact}: got {got}, expected {want}')

    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, 'abox.ttl'), 'w') as fh: fh.write(ttl)
    with open(os.path.join(outdir, 'facts.tsv'), 'w') as fh:
        fh.write('id\tsubject\tpredicate\tobject\tprob\n')
        for f, p in abox:
            s, pr_, o = (f[1][0], 'rdf:type', f[0]) if len(f[1]) == 1 else (f[1][0], f[0], f[1][1])
            fh.write(f'{ids[f]}\t{s}\t{pr_}\t{o}\t{frac(p)}\n')
    with open(os.path.join(outdir, 'materialization.nt'), 'w') as fh:
        fh.write(''.join(f'{nt_term(f)} .\n' for f in sorted(M)))
    bot = res['facts'].get((BOT, ()))
    truth = dict(
        family=fam['name'], instance=spec['name'], note=spec['note'], namespace=EX,
        n_uncertain=res['n_uncertain'], n_certain=res['n_certain'], worlds=res['worlds'],
        abox=[dict(id=ids[f], fact=fact_json(f), prob=frac(p)) for f, p in abox],
        pr_cons=frac(res['pr_cons']), pr_cons_float=float(res['pr_cons']),
        bot=dict(in_materialization=res['bot_in_M'], pr=frac(res['pr_bot']), pr_float=float(res['pr_bot']),
                 lineage=bot['lineage'] if bot else [], lineage_uncertain=bot['lineage_uncertain'] if bot else [],
                 read_once=bot['read_once'] if bot else True),
        guard_violations={k: sorted(v) for k, v in viol.items()},
        derivation_cycles=[sorted(fact_json(f) for f in c) for c in cycles],
        facts=facts_out, tags=sorted(tags),
        checks=[dict(kind=k, fact=None if x is None else (['Bot'] if x == BOT else list(x)), expected=w)
                for k, x, w in spec['checks']])
    with open(os.path.join(outdir, 'truth.json'), 'w') as fh:
        json.dump(truth, fh, ensure_ascii=False, indent=1)
    return truth


def main():
    t0 = time.time()
    if os.path.isdir(DATA): shutil.rmtree(DATA)
    manifest, coverage = [], defaultdict(list)
    for fam in FAM.FAMILIES:
        fdir = os.path.join(DATA, fam['name'])
        os.makedirs(fdir)
        rules = FAM.tbox_rules(fam['axioms'])
        ttl = os.path.join(fdir, 'tbox.ttl')
        tbox_graph(fam).serialize(ttl, format='turtle')
        with open(os.path.join(fdir, 'rules.jena'), 'w') as fh: fh.write(jena_rules(rules))
        with open(os.path.join(fdir, 'rules.json'), 'w') as fh:
            json.dump([dict(body=[[r, list(a)] for r, a in b], head=[h[0], list(h[1])]) for b, h in rules], fh, indent=1)
        rep = analyse_family(fam, rules, ttl)
        guards = [dict(g, sparql=f'ASK {{ ?a :{g["link"]} ?u . ?a :{g["link"]} ?v . ?u :{g["inv"]} ?v FILTER(?u != ?v) }}')
                  for g in fam['guards']]
        with open(os.path.join(fdir, 'family.json'), 'w') as fh:
            json.dump(dict(family=fam['name'], title=fam['title'], axioms=fam['axioms'], n_rules=len(rules),
                           rules_match_from_owl=rep['rules_match_from_owl'], relations=rep['relations'],
                           groups=rep['groups'], guards=guards), fh, ensure_ascii=False, indent=1)
        for spec in fam['instances'] + random_instances(fam):
            tr = run_instance(fam, rep, rules, spec, os.path.join(fdir, spec['name']))
            manifest.append(dict(family=fam['name'], instance=spec['name'], path=f'{fam["name"]}/{spec["name"]}',
                                 n_uncertain=tr['n_uncertain'], n_certain=tr['n_certain'], worlds=tr['worlds'],
                                 n_facts=len(tr['facts']), pr_cons=tr['pr_cons'], tags=tr['tags']))
            for t in tr['tags']: coverage[t].append(f'{fam["name"]}/{spec["name"]}')
            print(f'{fam["name"]:>13}/{spec["name"]:<26} uncertain {tr["n_uncertain"]:>2}  certain {tr["n_certain"]}  '
                  f'facts {len(tr["facts"]):>3}  Pr(cons) {tr["pr_cons_float"]:.4f}')
    with open(os.path.join(DATA, 'manifest.json'), 'w') as fh:
        json.dump(manifest, fh, ensure_ascii=False, indent=1)
    with open(os.path.join(DATA, 'coverage.json'), 'w') as fh:
        json.dump({t: coverage[t] for t in sorted(coverage)}, fh, ensure_ascii=False, indent=1)
    missing = [t for t in REQUIRED_TAGS if not coverage.get(t)]
    print(f'\n{len(manifest)} instances, {sum(m["n_facts"] for m in manifest)} facts, {time.time() - t0:.1f}s')
    for t in REQUIRED_TAGS: print(f'  {t:<26} {len(coverage.get(t, [])):>3} instances')
    if missing: raise SystemExit(f'missing coverage: {missing}')


if __name__ == '__main__':
    main()
