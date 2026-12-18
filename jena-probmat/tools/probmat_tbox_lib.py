#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probmat_tbox_lib: ontology -> rules -> relation levels -> conflict analysis of bottom
======================================================================================
- Rule format: (list of body atoms, head atom); an atom is (relation, tuple of variables); the head of bottom is ('Bot', ()).
  Variables are single lowercase letters; constants start with '#'.
- Translation:
  (1) relation names are full IRIs, so ex:Person and schema:Person stay distinct;
  (2) axiom coverage is counted axiom by axiom: translated into rules, outside OWL 2 RL, equality reasoning (counted only), annotations and declarations;
  (3) both directions of an inverse property are translated, and complex class expressions on either side;
  (4) OWL 1 class definitions (a named class with owl:intersectionOf and the like) are read as equivalent classes; a conjunct
      of a right-hand intersection that is outside RL (such as ∃r.B) is skipped and the other conjuncts are translated
      (C ⊑ A ⊓ ∃r.B entails C ⊑ A);
  (5) a rule that equals an earlier rule up to the names of its variables is kept once (counted in Onto.duplicates).
  With (3)-(5) the rules translated from univ-bench.owl match LUBM_L of RDFox (AAAI 2014) rule by rule.
- Reads OWL files (rdflib).
- conflict_analysis() applies only to TBoxes in which every rule except bottom and transitivity has a single body atom, as in many knowledge-graph ontologies:
  the unfolding of a class A(x) is a set of "directed relations" α(x) (a class C; R⁺, x in subject position; R⁻, x in object position),
  and Q⊥ is the OR of α(x) ∧ β(x). If both R⁺ and R⁻ of some R take part in conflicts, Q⊥ has no separator,
  and it embeds the H1 = B(x)∧R(x,y) ∨ R(x,y)∧D(y) of Dalvi-Suciu; h1_check() verifies this world by world on a small instance.
"""
import itertools, os, sys, importlib.util
from collections import defaultdict, Counter
from fractions import Fraction as F

import rdflib
from rdflib.namespace import RDF, RDFS, OWL, XSD

HERE = os.path.dirname(os.path.abspath(__file__))
BOT = 'Bot'

DISPLAY = [('http://schema.org/', 'schema:'), ('http://www.wikidata.org/entity/', 'wd:'),
           ('http://www.w3.org/2002/07/owl#', 'owl:'), ('http://www.w3.org/2000/01/rdf-schema#', 'rdfs:'),
           ('http://www.w3.org/1999/02/22-rdf-syntax-ns#', 'rdf:'), ('http://xmlns.com/foaf/0.1/', 'foaf:'),
           ('http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#', 'dul:'),
           ('http://www.w3.org/2003/01/geo/wgs84_pos#', 'wgs84:')]


def qn(k):
    for ns, p in DISPLAY:
        if k.startswith(ns):
            return p + k[len(ns):]
    return k


def _load(n, f):
    sp = importlib.util.spec_from_file_location(n, os.path.join(HERE, f))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m


class Onto:
    def __init__(self, name):
        self.name = name
        self.rules = []; self.rule_tag = []
        self.tags = Counter()             # rules by the kind of source axiom
        self.axioms = Counter()           # axiom coverage: 'translated:...', 'outside-RL:...', 'equality-only:...'
        self.classes, self.props = set(), set()
        self.notes = []
        self.duplicates = 0               # rules not added because they equal an earlier rule up to variable names
        self._keys = set()

    @staticmethod
    def rule_key(body, head):
        """The rule with its variables renamed by first occurrence (head first, then body) and its body atoms sorted, for duplicate detection."""
        ren = {}
        r = lambda t: t if t.startswith('#') else ren.setdefault(t, f'?{len(ren)}')
        h = (head[0], tuple(r(t) for t in head[1]))
        return h, tuple(sorted((p, tuple(r(t) for t in a)) for p, a in body))

    def add(self, body, head, tag):
        key = self.rule_key(body, head)
        if key in self._keys:
            self.duplicates += 1; return
        self._keys.add(key)
        self.rules.append((body, head)); self.tags[tag] += 1; self.rule_tag.append(tag)
        for rel, args in body + [head]:
            if rel == BOT: continue
            (self.classes if len(args) == 1 else self.props).add(rel)


# ---------------------------------------------------------------- OWL -> rules
LITERAL_NS = (str(XSD), 'http://www.w3.org/2000/01/rdf-schema#Literal',
              'http://www.w3.org/1999/02/22-rdf-syntax-ns#langString',
              'http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral',
              'http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral',
              'http://www.w3.org/1999/02/22-rdf-syntax-ns#HTML')
THING = str(OWL.Thing)
NOTHING = str(OWL.Nothing)


class UnsupportedDatatypeError(ValueError):
    """A class restriction requires datatype reasoning that the rule format cannot express."""


def _check_datatype_restrictions(g, literal_types):
    dtypes = set(g.subjects(RDF.type, RDFS.Datatype)) | {rdflib.URIRef(t) for t in literal_types}
    dprops = set(g.subjects(RDF.type, OWL.DatatypeProperty))

    def data_range(node, seen=None):
        if node in dtypes or (isinstance(node, rdflib.URIRef) and str(node).startswith(LITERAL_NS)):
            return True
        seen = set() if seen is None else seen
        if node in seen: return False
        seen.add(node)
        if g.value(node, OWL.onDatatype) is not None or g.value(node, OWL.datatypeComplementOf) is not None:
            return True
        for kind in (OWL.intersectionOf, OWL.unionOf, OWL.oneOf):
            head = g.value(node, kind)
            if head is not None and any(isinstance(v, rdflib.Literal) or data_range(v, seen)
                                        for v in rdf_list(g, head)):
                return True
        return False

    for kind in (OWL.someValuesFrom, OWL.allValuesFrom, OWL.hasValue, OWL.onDataRange):
        for restriction, value in g.subject_objects(kind):
            prop = g.value(restriction, OWL.onProperty)
            if (kind == OWL.onDataRange or prop in dprops
                    or (kind == OWL.hasValue and isinstance(value, rdflib.Literal))
                    or (kind != OWL.hasValue and data_range(value))):
                raise UnsupportedDatatypeError(
                    f'{kind.n3()} on {prop.n3() if prop is not None else restriction.n3()} '
                    'requires datatype reasoning, which ProbMat does not support')


def rdf_list(g, node):
    out = []
    while node is not None and node != RDF.nil:
        f = g.value(node, RDF.first)
        if f is not None: out.append(f)
        node = g.value(node, RDF.rest)
    return out


class _Vars:
    def __init__(self): self.i = 0
    def fresh(self):
        v = 'uvwpqrstabcdefghijklmn'[self.i % 22] + ('' if self.i < 22 else str(self.i // 22)); self.i += 1
        return v


def _lhs(g, ce, x, vs, depth=0, expand=False):
    """Left-hand class expression -> disjunction of bodies (a list of bodies); None if it cannot be translated.
    expand=True: a named class ce is not an atom; its own owl:intersectionOf / unionOf (an OWL 1 class definition) is translated."""
    if depth > 6: return None
    if isinstance(ce, rdflib.URIRef) and not expand:
        if str(ce) == NOTHING: return []
        return [[]] if str(ce) == THING else [[(str(ce), (x,))]]
    inter = g.value(ce, OWL.intersectionOf)
    if inter is not None:
        alts = [[]]
        for part in rdf_list(g, inter):
            sub = _lhs(g, part, x, vs, depth + 1)
            if sub is None: return None
            alts = [a + b for a in alts for b in sub]
        return alts
    uni = g.value(ce, OWL.unionOf)
    if uni is not None:
        out = []
        for part in rdf_list(g, uni):
            sub = _lhs(g, part, x, vs, depth + 1)
            if sub is None: return None
            out += sub
        return out
    onp = g.value(ce, OWL.onProperty)
    if onp is not None and isinstance(onp, rdflib.URIRef):
        svf = g.value(ce, OWL.someValuesFrom)
        if svf is not None:
            y = vs.fresh()
            sub = _lhs(g, svf, y, vs, depth + 1)
            if sub is None: return None
            return [[(str(onp), (x, y))] + b for b in sub]
        hv = g.value(ce, OWL.hasValue)
        if hv is not None and isinstance(hv, rdflib.URIRef):
            return [[(str(onp), (x, '#' + str(hv)))]]
    return None


def _rhs(g, ce, x, vs, depth=0, expand=False, dropped=None):
    """Right-hand class expression -> conjunction of heads (each item is (extra body atoms, head atom)); None if it cannot be translated.
    A conjunct of an intersection that cannot be translated (such as ∃r.B on the right) is skipped and recorded in dropped:
    C ⊑ A ⊓ ∃r.B entails C ⊑ A, so the remaining rules are a sound weakening; None only if no conjunct can be translated.
    expand as in _lhs."""
    if depth > 6: return None
    if isinstance(ce, rdflib.URIRef) and not expand:
        if str(ce) == NOTHING: return [([], (BOT, ()))]
        return [] if str(ce) == THING else [([], (str(ce), (x,)))]
    inter = g.value(ce, OWL.intersectionOf)
    if inter is not None:
        out, kept, skipped = [], 0, 0
        for part in rdf_list(g, inter):
            sub = _rhs(g, part, x, vs, depth + 1, dropped=dropped)
            if sub is None:
                if dropped is None: return None
                dropped.append(part); skipped += 1; continue
            out += sub; kept += 1
        return None if skipped and not kept else out
    comp = g.value(ce, OWL.complementOf)
    if comp is not None:
        sub = _lhs(g, comp, x, vs, depth + 1)
        if sub is None: return None
        return [(b, (BOT, ())) for b in sub]
    onp = g.value(ce, OWL.onProperty)
    if onp is not None and isinstance(onp, rdflib.URIRef):
        avf = g.value(ce, OWL.allValuesFrom)
        if avf is not None:
            y = vs.fresh()
            sub = _rhs(g, avf, y, vs, depth + 1, dropped=dropped)
            if sub is None: return None
            return [([(str(onp), (x, y))] + extra, head) for extra, head in sub]
        hv = g.value(ce, OWL.hasValue)
        if hv is not None and isinstance(hv, rdflib.URIRef):
            return [([], (str(onp), (x, '#' + str(hv))))]
        mc = g.value(ce, OWL.maxCardinality)
        if mc is not None and str(mc) == '0':
            y = vs.fresh()
            return [([(str(onp), (x, y))], (BOT, ()))]
        mqc = g.value(ce, OWL.maxQualifiedCardinality)
        if mqc is not None and str(mqc) == '0':
            y = vs.fresh(); oc = g.value(ce, OWL.onClass)
            sub = [[]] if oc is None else _lhs(g, oc, y, vs, depth + 1)
            if sub is None: return None
            return [([(str(onp), (x, y))] + b, (BOT, ())) for b in sub]
    return None


def _is_equality_restriction(g, ce):
    for p in (OWL.maxCardinality, OWL.maxQualifiedCardinality, OWL.cardinality, OWL.qualifiedCardinality):
        v = g.value(ce, p)
        if v is not None and str(v) == '1': return True
    return False


def translate_graph(g, name, literal_types=()):
    """OWL 2 RL axioms without equality -> rules; datatype class restrictions raise UnsupportedDatatypeError.
    literal_types: extra datatype IRIs (skipped when they occur as property ranges)."""
    literal_types = tuple(literal_types)
    _check_datatype_restrictions(g, literal_types)
    o = Onto(name)
    dtypes = {str(s) for s in g.subjects(RDF.type, RDFS.Datatype)} | set(literal_types)
    dprops = {str(s) for s in g.subjects(RDF.type, OWL.DatatypeProperty)}
    is_lit = lambda u: isinstance(u, rdflib.URIRef) and (str(u).startswith(LITERAL_NS) or str(u) in dtypes)

    def sub_class(c, d, tag, lhs_expand=False, rhs_expand=False):
        """c ⊑ d as rules. Returns 'ok'; 'partial' when conjuncts of a right-hand intersection were skipped; None or an equality tag if it cannot be translated."""
        vs = _Vars(); dropped = []
        lhs = _lhs(g, c, 'x', vs, expand=lhs_expand); rhs = _rhs(g, d, 'x', vs, expand=rhs_expand, dropped=dropped)
        if lhs is None or rhs is None:
            if rhs is None and _is_equality_restriction(g, d): return 'equality-only:≤1 restriction'
            return None
        lhs = [b or [(THING, ('x',))] for b in lhs]
        for body in lhs:
            for extra, head in rhs:
                if head[0] != BOT and len(body) == 1 and body[0] == head and not extra: continue
                o.add(body + extra, head, tag if len(body) + len(extra) == 1 else tag + '(multi-atom)')
        return 'partial' if dropped else 'ok'

    def verdict(rs, what):
        if all(r == 'ok' for r in rs): return 'translated:' + what
        if any(r in ('ok', 'partial') for r in rs): return 'partly-translated:' + what
        if len(rs) == 1 and rs[0]: return rs[0]          # equality tag
        return 'outside-RL:' + what

    for s, _, d in g.triples((None, RDFS.subClassOf, None)):
        r = sub_class(s, d, 'A⊑B' if isinstance(s, rdflib.URIRef) and isinstance(d, rdflib.URIRef) else 'complex⊑')
        o.axioms[verdict([r], 'subClassOf')] += 1
    for s, _, d in g.triples((None, OWL.equivalentClass, None)):
        r1 = sub_class(s, d, 'A≡B' if isinstance(s, rdflib.URIRef) and isinstance(d, rdflib.URIRef) else 'complex≡')
        r2 = sub_class(d, s, 'A≡B' if isinstance(s, rdflib.URIRef) and isinstance(d, rdflib.URIRef) else 'complex≡')
        o.axioms[verdict([r1, r2], 'equivalentClass')] += 1
    # OWL 1 class definitions: a named class with its own owl:intersectionOf / unionOf / complementOf / oneOf, meaning
    # C ≡ that expression (the OWL API reads it as EquivalentClasses). univ-bench.owl defines Chair, Dean, Director,
    # Employee, Student and TeachingAssistant this way.
    for kind in (OWL.intersectionOf, OWL.unionOf, OWL.complementOf, OWL.oneOf):
        for s in sorted({s for s in g.subjects(kind, None) if isinstance(s, rdflib.URIRef)}):
            r1 = sub_class(s, s, 'complex≡', rhs_expand=True)
            r2 = sub_class(s, s, 'complex≡', lhs_expand=True)
            o.axioms[verdict([r1, r2], kind.fragment + ' (named class definition)')] += 1
    for s, _, d in g.triples((None, RDFS.subPropertyOf, None)):
        if isinstance(s, rdflib.URIRef) and isinstance(d, rdflib.URIRef):
            if s != d: o.add([(str(s), ('x', 'y'))], (str(d), ('x', 'y')), 'p⊑q')
            o.axioms['translated:subPropertyOf'] += 1
        else: o.axioms['outside-RL:subPropertyOf'] += 1
    for s, _, d in g.triples((None, OWL.equivalentProperty, None)):
        if isinstance(s, rdflib.URIRef) and isinstance(d, rdflib.URIRef) and s != d:
            o.add([(str(s), ('x', 'y'))], (str(d), ('x', 'y')), 'p≡q')
            o.add([(str(d), ('x', 'y'))], (str(s), ('x', 'y')), 'p≡q')
        o.axioms['translated:equivalentProperty'] += 1
    for s, _, d in g.triples((None, OWL.inverseOf, None)):
        if isinstance(s, rdflib.URIRef) and isinstance(d, rdflib.URIRef):
            o.add([(str(s), ('x', 'y'))], (str(d), ('y', 'x')), 'inverse')
            o.add([(str(d), ('x', 'y'))], (str(s), ('y', 'x')), 'inverse')
            o.axioms['translated:inverseOf'] += 1
        else: o.axioms['outside-RL:inverseOf'] += 1
    for kind, pos in ((RDFS.domain, 0), (RDFS.range, 1)):
        for p, _, c in g.triples((None, kind, None)):
            if not isinstance(p, rdflib.URIRef): o.axioms['outside-RL:' + kind.fragment] += 1; continue
            if pos == 1 and (str(p) in dprops or is_lit(c)):
                o.axioms['data-range-skipped:range'] += 1; continue
            vs = _Vars(); dropped = []; rhs = _rhs(g, c, 'x' if pos == 0 else 'y', vs, dropped=dropped)
            if rhs is None: o.axioms['outside-RL:' + kind.fragment] += 1; continue
            for extra, head in rhs:
                o.add([(str(p), ('x', 'y'))] + extra, head, kind.fragment if not extra else kind.fragment + '(multi-atom)')
            o.axioms[('partly-translated:' if dropped else 'translated:') + kind.fragment] += 1
    for s in g.subjects(RDF.type, OWL.SymmetricProperty):
        o.add([(str(s), ('x', 'y'))], (str(s), ('y', 'x')), 'symmetric'); o.axioms['translated:Symmetric'] += 1
    for s in g.subjects(RDF.type, OWL.TransitiveProperty):
        o.add([(str(s), ('x', 'y')), (str(s), ('y', 'z'))], (str(s), ('x', 'z')), '★transitive')
        o.axioms['translated:Transitive'] += 1
    for s in g.subjects(RDF.type, OWL.AsymmetricProperty):
        o.add([(str(s), ('x', 'y')), (str(s), ('y', 'x'))], (BOT, ()), '★asymmetric'); o.axioms['translated:Asymmetric'] += 1
    for s in g.subjects(RDF.type, OWL.IrreflexiveProperty):
        o.add([(str(s), ('x', 'x'))], (BOT, ()), 'irreflexive'); o.axioms['translated:Irreflexive'] += 1
    for s, _, lst in g.triples((None, OWL.propertyChainAxiom, None)):
        ch = rdf_list(g, lst)
        if len(ch) >= 2 and all(isinstance(x, rdflib.URIRef) for x in ch):
            v = [f'v{i}' for i in range(len(ch) + 1)]
            o.add([(str(ch[i]), (v[i], v[i + 1])) for i in range(len(ch))], (str(s), (v[0], v[-1])), '★chain')
            o.axioms['translated:propertyChain'] += 1
        else: o.axioms['outside-RL:propertyChain'] += 1
    def disjoint(s, d):
        vs = _Vars(); l1 = _lhs(g, s, 'x', vs); l2 = _lhs(g, d, 'x', vs)
        if l1 is None or l2 is None: return None
        for b1 in l1:
            for b2 in l2: o.add((b1 + b2) or [(THING, ('x',))], (BOT, ()), '★disjoint')
        return 'ok'

    for s, _, d in g.triples((None, OWL.disjointWith, None)):
        o.axioms[verdict([disjoint(s, d)], 'disjointWith')] += 1
    for adc in g.subjects(RDF.type, OWL.AllDisjointClasses):
        mem = rdf_list(g, g.value(adc, OWL.members))
        results = [disjoint(a, b) for a, b in itertools.combinations(mem, 2)]
        o.axioms[verdict(results or [None], 'AllDisjointClasses')] += 1
    for s, _, lst in g.triples((None, OWL.disjointUnionOf, None)):
        mem = [x for x in rdf_list(g, lst) if isinstance(x, rdflib.URIRef)]
        for m in mem: o.add([(str(m), ('x',))], (str(s), ('x',)), 'A⊑B')
        for a, b in itertools.combinations(mem, 2):
            o.add([(str(a), ('x',)), (str(b), ('x',))], (BOT, ()), '★disjoint')
        o.axioms['partly-translated:disjointUnionOf'] += 1
    for s, _, d in g.triples((None, OWL.propertyDisjointWith, None)):
        o.add([(str(s), ('x', 'y')), (str(d), ('x', 'y'))], (BOT, ()), '★propDisjoint')
        o.axioms['translated:propertyDisjointWith'] += 1
    for adp in g.subjects(RDF.type, OWL.AllDisjointProperties):
        mem = [x for x in rdf_list(g, g.value(adp, OWL.members)) if isinstance(x, rdflib.URIRef)]
        for a, b in itertools.combinations(mem, 2):
            o.add([(str(a), ('x', 'y')), (str(b), ('x', 'y'))], (BOT, ()), '★propDisjoint')
        o.axioms['translated:AllDisjointProperties'] += 1
    for t, lab in ((OWL.FunctionalProperty, 'Functional'), (OWL.InverseFunctionalProperty, 'InverseFunctional')):
        n = sum(1 for _ in g.subjects(RDF.type, t))
        if n: o.axioms['equality-only:' + lab] += n
    for p, lab in ((OWL.hasKey, 'hasKey'), (OWL.sameAs, 'sameAs')):
        n = sum(1 for _ in g.triples((None, p, None)))
        if n: o.axioms['equality-only:' + lab] += n
    n = sum(1 for _ in g.subjects(RDF.type, OWL.ReflexiveProperty))
    if n: o.axioms['outside-RL:Reflexive'] += n
    return o


def from_owl(path, name=None):
    g = rdflib.Graph(); g.parse(path)
    return translate_graph(g, name or os.path.basename(path)), g


def coverage(o):
    """Data ranges (ranges that are datatypes) count as covered: they only type literals and do not affect reasoning over classes and properties."""
    tot = Counter()
    for k, v in o.axioms.items(): tot[k.split(':', 1)[0]] += v
    logical = sum(tot.values()); eq = tot.get('equality-only', 0)
    done = sum(tot.get(k, 0) for k in ('translated', 'partly-translated', 'weakened', 'data-range-skipped'))
    return dict(by_kind=dict(tot), logical_axioms=logical, equality_only=eq,
                covered_share_excl_equality=done / max(1, logical - eq))


# ---------------------------------------------------------------- refined levels: the unfolder decides boundedness, hierarchy and inversion decide safety
_PL = None


def _plangen():
    global _PL
    if _PL is None: _PL = _load('plangen_lib', 'plangen_lib.py')
    return _PL


def _unify(head_args, atom_args):
    """Unify a rule head with a query atom. Returns (rule variable -> query term, query variable -> representative), or None on a clash of constants."""
    parent = {}

    def f(u):
        parent.setdefault(u, u)
        while parent[u] != u:
            parent[u] = parent[parent[u]]; u = parent[u]
        return u

    def join(a, b):
        ra, rb = f(a), f(b)
        if ra == rb: return True
        if ra.startswith('#') and rb.startswith('#'): return False
        if ra.startswith('#'): parent[rb] = ra
        else: parent[ra] = rb
        return True

    rsub = {}
    for hv, t in zip(head_args, atom_args):
        if hv.startswith('#'):
            if not join(hv, t): return None
        elif hv in rsub:
            if not join(rsub[hv], t): return None
        else: rsub[hv] = t
    rsub = {k: f(v) for k, v in rsub.items()}
    qsub = {u: f(u) for u in list(parent) if u.startswith('?') and f(u) != u}
    return rsub, qsub


DEFAULT_STEPS = 2_000_000


class Unfolder:
    """Unfold the atomic query P(#a) or P(#a,#c) into a minimal UCQ. Same absorption test as plangen_lib.Unfolder, plus constants and repeated variables in rules."""

    def __init__(self, rules):
        self.byhead = defaultdict(list)
        for body, head in rules:
            if head[0] != BOT: self.byhead[head[0]].append((body, head))
        self.n = itertools.count()

    def expand(self, cq, atom):
        pred, args = atom; rest = cq - {atom}
        for body, head in self.byhead.get(pred, ()):
            if len(head[1]) != len(args): continue
            u = _unify(head[1], args)
            if u is None: continue
            rsub, qsub = u
            for a in body:
                for v in a[1]:
                    if not v.startswith('#') and v not in rsub: rsub[v] = f'?v{next(self.n)}'
            sq = lambda t: qsub.get(t, t)
            new = {(p, tuple(sq(t) for t in a)) for p, a in rest}
            new |= {(p, tuple(v if v.startswith('#') else sq(rsub[v]) for v in a)) for p, a in body}
            yield frozenset(new)

    def unfold(self, pred, arity, max_depth=40, max_atoms=5, max_cqs=300, steps=None, seconds=None):
        """The minimal UCQ of P(#a) or P(#a,#c) and its status; see unfold_query."""
        q = frozenset([(pred, ('#a',) if arity == 1 else ('#a', '#c'))])
        return self.unfold_query([q], max_depth, max_atoms, max_cqs, steps, seconds)

    def unfold_query(self, ucq, max_depth=40, max_atoms=5, max_cqs=300, steps=None, seconds=None, prune=None,
                     stats=None):
        """Unfold a minimal UCQ round by round. Returns (minimal UCQ, status): 'bounded' (exact), 'truncated' (CQs of more
        than max_atoms atoms were cut) or 'not-stable' (a cap was hit). The caps are max_depth rounds, max_cqs CQs and
        steps, a budget of expansions, homomorphism tests and candidate atoms tried in them, checked at every step, so
        the result does not depend on the machine or its load (DEFAULT_STEPS when neither steps nor seconds is given;
        seconds caps the wall-clock time). The caps apply only once a CQ of several atoms takes part: an
        unfolding whose CQs all have one atom has finitely many of them (one per relation and pattern of terms), so it
        always ends, whatever its size.
        prune(cq, steps), if given, drops a new CQ (for CQs known to be redundant together with all their expansions).
        stats, a dict if given, receives the budget under 'budget' (its n is the number of steps taken)."""
        L = _plangen()
        if steps is None and seconds is None: steps = DEFAULT_STEPS
        budget = L.Steps(steps, seconds)
        if stats is not None: stats['budget'] = budget
        frontier, truncated = list(ucq), False
        depth = 0
        while True:
            depth += 1
            single = all(len(c) == 1 for c in ucq)
            budget.capped = not single
            if not single:
                if depth > max_depth: return ucq, ('truncated' if truncated else 'not-stable')
                if len(ucq) > max_cqs: return ucq, 'not-stable'
            index = L.pred_index(ucq)
            new = []
            try:
                for cq in frontier:
                    for atom in cq:
                        if atom[0] not in self.byhead: continue
                        for nc in self.expand(cq, atom):
                            budget.take()
                            nc = L.core(nc, budget)
                            if L.absorbed(nc, ucq, index, budget): continue
                            if prune is not None and prune(nc, budget): continue
                            if len(nc) > max_atoms: truncated = True; continue
                            if len(nc) > 1: budget.capped = True
                            new.append(nc)
                if not new: return ucq, ('truncated' if truncated else 'bounded')
                merged = L.minimize(ucq + new, budget)
            except L.StepLimit:
                return ucq, 'not-stable'
            old = set(ucq)
            frontier = [c for c in merged if c not in old]; ucq = merged
            if not frontier: return ucq, ('truncated' if truncated else 'bounded')


def ucq_safety(ucq):
    """Hierarchy and inversion check (a binary relation has only two argument orders): every CQ hierarchical and no relation with opposite directions in two CQs => safe
    (inversion-free, Jha-Suciu). A non-hierarchical CQ is a #P-hard pattern; with an inversion the algorithm of Dalvi-Suciu usually gets stuck,
    and only the special cases with Möbius cancellation are safe, which this test does not distinguish. Returns (verdict, inverted relations)."""
    orient = defaultdict(set)
    for cq in ucq:
        atoms = list(cq); at = defaultdict(set)
        for i, (p, args) in enumerate(atoms):
            for t in args:
                if t.startswith('?'): at[t].add(i)
        for u, v in itertools.combinations(list(at), 2):
            a, b = at[u], at[v]
            if not (a <= b or b <= a or not (a & b)):
                return 'non-hierarchical', [' ∧ '.join(f"{qn(p)}({','.join(args)})" for p, args in sorted(atoms))]
        for p, args in atoms:
            if len(args) == 2 and args[0] != args[1] and all(t.startswith('?') for t in args):
                a, b = at[args[0]], at[args[1]]
                if a > b: orient[p].add(1)
                elif b > a: orient[p].add(-1)
    inv = sorted(p for p, s in orient.items() if len(s) == 2)
    return ('inversion', inv) if inv else ('safe', [])


TAGBIT = {'★transitive': 1, '★chain': 2}
LINEAR_OTHER, NONLINEAR_OTHER = 4, 8


def classify_relations(o, deadline=None, **caps):
    """The level of every relation: L0 (no multi-atom rule, or only single-atom CQs after unfolding and absorption) / L1-safe / L1-inversion / L1-nonhier /
    L1-undetermined (unfolding beyond the caps) / L2 (unbounded rewriting).
    The source of L2 is a multi-atom rule in a recursive component it depends on: 1 transitivity, 2 property chain, 4 other linear recursion (one body atom inside the component,
    such as ∃r.A ⊑ A or C ⊑ ∀r.C, reducible to reachability), 8 other nonlinear recursion."""
    dep = defaultdict(set); multi = []; rels = set()
    for (body, head), tag in zip(o.rules, o.rule_tag):
        for a in body: rels.add(a[0])
        if head[0] == BOT: continue
        rels.add(head[0])
        for a in body: dep[head[0]].add(a[0])
        if len(body) >= 2: multi.append((head[0], {a[0] for a in body}, tag))
    ge2 = {h for h, _, _ in multi}; changed = True
    while changed:
        changed = False
        for h, bs in dep.items():
            if h not in ge2 and bs & ge2: ge2.add(h); changed = True
    comps, comp_of = _tarjan(rels, dep)
    rec_bits = defaultdict(int)
    for (body, head), tag in zip(o.rules, o.rule_tag):
        if head[0] == BOT or len(body) < 2: continue
        c = comp_of[head[0]]
        inside = sum(1 for a in body if comp_of[a[0]] == c)
        if inside: rec_bits[c] |= TAGBIT.get(tag, LINEAR_OTHER if inside == 1 else NONLINEAR_OTHER)
    seed = {v: rec_bits[comp_of[v]] for v in rels if comp_of[v] in rec_bits}
    upstream = _scc_dp(rels, dep, seed)
    import time
    U = Unfolder(o.rules); out = {}
    for p in sorted(rels):
        if p not in ge2: out[p] = ('L0', 0, []); continue
        if deadline is not None and time.time() > deadline:
            out[p] = ('L1-undetermined', upstream[p], ['deadline']); continue
        arity = 1 if p in o.classes else 2
        ucq, st = U.unfold(p, arity, **caps)
        if st == 'bounded' and all(len(cq) == 1 for cq in ucq):
            out[p] = ('L0', 0, [])
        elif st == 'bounded':
            s, inv = ucq_safety(ucq)
            out[p] = ({'safe': 'L1-safe', 'inversion': 'L1-inversion', 'non-hierarchical': 'L1-nonhier'}[s], 0, inv)
        elif upstream[p]:
            out[p] = ('L2', upstream[p], [])
        else:
            out[p] = ('L1-undetermined', 0, [])
    return out


# ---------------------------------------------------------------- conflict analysis of bottom (single-body TBoxes)
def _is_var(t): return not t.startswith('#')


def signed_graph(o):
    """Single-body rules -> derivation edges between directed relations; returns (succ, disjoint class pairs, property disjointness constraints, skipped rules).
    Nodes: ('C', class), ('+', property), ('-', property). Transitive rules do not change "whether x has an R edge in a given direction", so they are skipped."""
    succ = defaultdict(set); disj = set(); pdisj = []; skipped = Counter()
    for body, head in o.rules:
        hp, ha = head
        if hp == BOT:
            if len(body) == 2 and all(len(a[1]) == 1 for a in body) and body[0][1] == body[1][1]:
                a, b = body[0][0], body[1][0]
                if a != b: disj.add((min(a, b), max(a, b)))
                else: skipped['⊥:A⊓A'] += 1
            elif len(body) == 2 and all(len(a[1]) == 2 for a in body):
                (r, ra), (s, sa) = body
                if set(ra) == set(sa) and len(set(ra)) == 2: pdisj.append((r, s, ra == sa))
                else: skipped['⊥:other binary'] += 1
            elif len(body) == 1 and len(body[0][1]) == 2 and body[0][1][0] == body[0][1][1]:
                skipped['⊥:irreflexive'] += 1
            else: skipped['⊥:other shape'] += 1
            continue
        if len(body) == 2 and len(ha) == 2 and body[0][0] == body[1][0] == hp:
            skipped['transitive'] += 1; continue
        if len(body) != 1: skipped['multi-atom'] += 1; continue
        bp, ba = body[0]
        if not all(_is_var(t) for t in ba + ha): skipped['with constants'] += 1; continue
        if len(ba) == 1 and len(ha) == 1:
            succ[('C', bp)].add(('C', hp))
        elif len(ba) == 2 and len(ha) == 1:
            succ[('+' if ha[0] == ba[0] else '-', bp)].add(('C', hp))
        elif len(ba) == 2 and len(ha) == 2:
            same = ha == ba
            succ[('+', bp)].add(('+' if same else '-', hp))
            succ[('-', bp)].add(('-' if same else '+', hp))
        else: skipped['other single-body'] += 1
    return succ, disj, pdisj, skipped


def _scc_dp(nodes, succ, seed):
    """The seed bit set (an int bit mask) that every node reaches in the derivation graph. Iterative Tarjan plus a DP in reverse topological order."""
    comps, comp_of = _tarjan(nodes, succ)
    # Tarjan outputs the components in reverse topological order: a component finished earlier does not depend on one finished later
    val = [0] * len(comps)
    for ci, comp in enumerate(comps):
        m = 0
        for v in comp:
            m |= seed.get(v, 0)
            for w in succ.get(v, ()):
                cj = comp_of[w]
                if cj != ci: m |= val[cj]
        val[ci] = m
    return {v: val[comp_of[v]] for v in nodes}


def _tarjan(nodes, succ):
    idx, low, on, stk, comp_of, comps = {}, {}, set(), [], {}, []
    c = [0]
    for v0 in nodes:
        if v0 in idx: continue
        work = [(v0, iter(succ.get(v0, ())))]
        idx[v0] = low[v0] = c[0]; c[0] += 1; stk.append(v0); on.add(v0)
        while work:
            v, it = work[-1]; adv = False
            for w in it:
                if w not in idx:
                    idx[w] = low[w] = c[0]; c[0] += 1; stk.append(w); on.add(w)
                    work.append((w, iter(succ.get(w, ())))); adv = True; break
                elif w in on: low[v] = min(low[v], idx[w])
            if adv: continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = stk.pop(); on.discard(w); comp.append(w); comp_of[w] = len(comps)
                    if w == v: break
                comps.append(comp)
    return comps, comp_of


def conflict_analysis(o, examples=8):
    succ, disj, pdisj, skipped = signed_graph(o)
    nodes = set(succ) | {w for vs in succ.values() for w in vs}
    for a, b in disj: nodes |= {('C', a), ('C', b)}
    for r, s, _ in pdisj: nodes |= {('+', r), ('-', r), ('+', s), ('-', s)}
    for p in o.props: nodes |= {('+', p), ('-', p)}
    for c in o.classes: nodes.add(('C', c))
    K = sorted({x for pr in disj for x in pr})
    bit = {k: 1 << i for i, k in enumerate(K)}
    dmask = defaultdict(int)
    for a, b in disj: dmask[a] |= bit[b]; dmask[b] |= bit[a]
    reach = _scc_dp(nodes, succ, {('C', k): bit[k] for k in K})

    def degenerate(m):
        mm = m
        while mm:
            low = mm & -mm; k = K[low.bit_length() - 1]
            if dmask[k] & m: return True
            mm ^= low
        return False

    involved = {v for v, m in reach.items() if m}
    degen = {v for v in involved if degenerate(reach[v])}
    classes_all = {v for v in nodes if v[0] == 'C'}
    props_all = {v[1] for v in nodes if v[0] != 'C'}
    unsat_classes = sorted(v[1] for v in degen if v[0] == 'C')
    inv_props = sorted(p for p in props_all if ('+', p) in involved and ('-', p) in involved)
    sat = lambda k: ('C', k) not in degen

    def partner(m):
        mm = m
        while mm:
            low = mm & -mm; a = K[low.bit_length() - 1]
            cand = dmask[a]
            while cand:
                lb = cand & -cand; b = K[lb.bit_length() - 1]
                if sat(b): return a, b
                cand ^= lb
            mm ^= low
        return None

    witnesses = []
    for p in inv_props:
        if ('+', p) in degen or ('-', p) in degen: continue
        l, r = partner(reach[('+', p)]), partner(reach[('-', p)])
        if l and r: witnesses.append(dict(R=p, B=l[1], A_dom=l[0], D=r[1], A_rng=r[0]))
    # Relations unrelated to bottom: their support (the base relations that derive them) contains no base relation involved in Q⊥
    base_involved = set()
    for v in involved:
        base_involved.add(v[1] if v[0] != 'C' else ('C', v[1]))
    pred = defaultdict(set)
    for u, ws in succ.items():
        for w in ws: pred[w].add(u)
    st = [('+', r) for r, s, _ in pdisj] + [('+', s) for r, s, _ in pdisj]
    seen = set(st)
    while st:
        u = st.pop()
        for w in pred.get(u, ()):
            if w not in seen: seen.add(w); st.append(w)
    base_involved |= {v[1] for v in seen if v[0] != 'C'}
    start = []
    for b in base_involved:
        if isinstance(b, tuple): start.append(b)
        else: start += [('+', b), ('-', b)]
    dep, st = set(start), list(start)
    while st:
        u = st.pop()
        for w in succ.get(u, ()):
            if w not in dep: dep.add(w); st.append(w)
    rel_nodes = {c: [('C', c)] for c in o.classes}
    rel_nodes.update({p: [('+', p), ('-', p)] for p in o.props})
    independent = sorted(k for k, vs in rel_nodes.items() if not any(v in dep for v in vs))
    return dict(
        disjoint_class_pairs=len(disj), classes_in_disjointness=len(K), property_disjointness=len(pdisj),
        skipped_rule_shapes=dict(skipped),
        signed_nodes=len(nodes), involved_signed_nodes=len(involved),
        involved_classes=sum(1 for v in involved if v[0] == 'C'), classes=len(classes_all),
        involved_prop_signs=sum(1 for v in involved if v[0] != 'C'), props=len(props_all),
        unsatisfiable_classes=len(unsat_classes), unsatisfiable_class_examples=[qn(c) for c in unsat_classes[:examples]],
        degenerate_prop_signs=sorted(f"{v[0]}{qn(v[1])}" for v in degen if v[0] != 'C')[:examples],
        degenerate_prop_signs_n=sum(1 for v in degen if v[0] != 'C'),
        inverted_props=len(inv_props), inverted_prop_examples=[qn(p) for p in inv_props[:examples]],
        h1_witnesses=len(witnesses), h1_witness_examples=[{k: qn(v) for k, v in w.items()} for w in witnesses[:examples]],
        separator_exists=(False if inv_props else (None if pdisj else True)),
        bot_independent_relations=len(independent), relations=len(rel_nodes),
        bot_independent_examples=[qn(k) for k in independent[:examples]],
    ), witnesses, (succ, disj, pdisj)


# ---------------------------------------------------------------- world-by-world check of the H1 embedding
def _materialize(rules, facts):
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
                            if not _is_var(v):
                                if v[1:] != t: ok = False; break
                            elif e.setdefault(v, t) != t: ok = False; break
                        if ok: nxt.append(e)
                envs = nxt
                if not envs: break
            for env in envs:
                f = (head[0], tuple(env[v] if _is_var(v) else v[1:] for v in head[1]))
                if f not in db: db.add(f); by[f[0]].add(f[1]); changed = True
    return db


def relevant_rules(rules, rels):
    have = set(rels); keep = []; changed = True; used = set()
    while changed:
        changed = False
        for i, (body, head) in enumerate(rules):
            if i in used: continue
            if all(a[0] in have for a in body):
                used.add(i); keep.append((body, head))
                if head[0] not in have: have.add(head[0]); changed = True
    return keep


def h1_check(o, w, seed=5):
    """B(x1),B(x2); R edges x1->y1, x2->y1, x2->y2; D(y1),D(y2). Computes Pr(bottom) by world-by-world materialization and compares it with the H1 formula."""
    import random
    rnd = random.Random(seed); r = lambda: F(rnd.randint(1, 9), 10)
    X, Y = ['x1', 'x2'], ['y1', 'y2']; E = [('x1', 'y1'), ('x2', 'y1'), ('x2', 'y2')]
    pB = {x: r() for x in X}; pR = {e: r() for e in E}; pD = {y: r() for y in Y}
    facts = {(w['B'], (x,)): pB[x] for x in X}
    facts.update({(w['R'], e): pR[e] for e in E})
    facts.update({(w['D'], (y,)): pD[y] for y in Y})
    rules = relevant_rules(o.rules, {w['B'], w['R'], w['D']})
    items = list(facts.items()); pbot = F(0); h1 = F(0)
    for bits in itertools.product([0, 1], repeat=len(items)):
        wt = F(1); world = set(); v = {}
        for (f, p), b in zip(items, bits):
            wt *= p if b else 1 - p; v[f] = b
            if b: world.add(f)
        if (BOT, ()) in _materialize(rules, world): pbot += wt
        if any(v[(w['R'], (x, y))] and (v[(w['B'], (x,))] or v[(w['D'], (y,))]) for (x, y) in E): h1 += wt
    return dict(rules_used=len(rules), facts=len(facts), pr_bot=str(pbot), pr_bot_float=float(pbot),
                h1_formula=str(h1), equal=(pbot == h1))
