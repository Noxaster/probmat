#!/usr/bin/env python3
"""
Tests of plangen.py.
Guards:
  * One link and one inverted property give the violators query of a single pattern.
  * Several inverted properties and links give one pattern per pair of links and inverted property, and the
    violators query is their UNION.
  * Soundness on random instances: for a rewriting that inverts on two properties through two links, the guarded
    plan equals the probability by enumeration of the possible worlds for every individual outside the violators,
    and the violators are not empty on every instance.
Scale:
  * A rewriting of single atoms has no cap: 400 subclasses give a bounded rewriting of 401 CQs and a safe plan with
    401 atoms, an independent union.
  * Caps count steps: an unbounded rewriting stops with the same UCQ and status on every run.
  * The indexed minimization keeps the same CQs in the same order as the test of all pairs.
Bottom:
  * bottom_groups gives the groups, their safety and their rules that the complete unfolding of the rewriting of bottom
    gives, and BottomChase decides for every CQ of every rewriting what the homomorphisms from that rewriting decide:
    on hand-made TBoxes (disjointness with a killed class, a killed class whose rewriting has a CQ of two atoms,
    irreflexive, asymmetric and disjoint properties, a three-atom body) and on random TBoxes, wherever the complete
    unfolding ends and every bottom rule lies in one of its groups.
  * An unbounded rewriting of bottom gives a coarse group: unsafe, flagged, and holding the relations of every CQ
    that the complete unfolding finds up to depth 6.
Usage: python3 tools/plangen/test_plangen.py
"""
import os, sys
if os.environ.get('PYTHONHASHSEED') != '0':
    os.execvpe(sys.executable, [sys.executable] + sys.argv, {**os.environ, 'PYTHONHASHSEED': '0'})
import itertools, json, random, shutil, subprocess, tempfile, unittest  # noqa: E402
from collections import defaultdict  # noqa: E402
from fractions import Fraction  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plangen as G  # noqa: E402


def cq(*atoms):
    return frozenset((a[0], tuple(a[1:])) for a in atoms)


# S1 is reached through L(a, u) in one CQ and through M(u, a) in the other, with u at both ends of S1; S2 through
# L(a, u) at both ends
UCQ = [cq(('L', '#a', '?u'), ('S1', '?u', '?x')),
       cq(('M', '?u', '#a'), ('S1', '?x', '?u')),
       cq(('L', '#a', '?u'), ('S2', '?u', '?x')),
       cq(('L', '#a', '?u'), ('S2', '?x', '?u'))]


def holds(ucq, a, world):
    """Whether some CQ of the rewriting maps into the world with #a -> a."""
    individuals = {x for _, args in world for x in args}
    for c in ucq:
        atoms = sorted(c)
        variables = sorted({t for _, args in atoms for t in args if G.is_var(t)})
        for values in itertools.product(sorted(individuals), repeat=len(variables)):
            env = {'#a': a, **dict(zip(variables, values))}
            if all((p, tuple(env[t] for t in args)) in world for p, args in atoms):
                return True
    return False


def violators(guard, facts):
    def linked(link, direction, a, u):
        return (link, (a, u) if direction == 'out' else (u, a)) in facts
    individuals = sorted({x for _, args in facts for x in args})
    out = set()
    for a in individuals:
        for pat in guard['patterns']:
            if any(linked(pat['link_u'], pat['direction_u'], a, u) and linked(pat['link_v'], pat['direction_v'], a, v)
                   and (pat['inv'], (u, v)) in facts for u in individuals for v in individuals):
                out.add(a)
    return out


def inverted_of(plan):
    out = set()

    def walk(n):
        if n[0] == 'project': out.update(n[4]); walk(n[3])
        elif n[0] in ('or', 'and'): [walk(c) for c in n[1]]
        elif n[0] == 'sum': [walk(c) for _, c in n[1]]
        elif n[0] == 'shannon': walk(n[2]); walk(n[3])
    walk(plan)
    return out


class TestGuards(unittest.TestCase):
    def test_one_link_and_one_inverted_property_give_a_single_pattern(self):
        ucq = [cq(('L', '#a', '?u'), ('S', '?u', '?x')), cq(('L', '#a', '?u'), ('S', '?x', '?u'))]
        g = G.guard_of(ucq, {'S'})
        self.assertEqual(g['violators'], G.PREFIXES + 'SELECT DISTINCT ?a WHERE { ?a :L ?u . ?a :L ?v . ?u :S ?v }\n')
        self.assertEqual((g['link'], g['direction'], g['inv']), ('L', 'out', 'S'))
        self.assertEqual(len(g['patterns']), 1)

    def test_several_links_and_inverted_properties_give_the_union_of_their_patterns(self):
        g = G.guard_of(UCQ, {'S1', 'S2'})
        self.assertEqual(g['inv'], 'S1,S2')
        self.assertEqual(g['link'], 'L,M')
        self.assertEqual(len(g['patterns']), 8)
        self.assertEqual(g['violators'].count(' UNION '), 7)
        for p in g['patterns']:
            lu = f'?a :{p["link_u"]} ?u' if p['direction_u'] == 'out' else f'?u :{p["link_u"]} ?a'
            lv = f'?a :{p["link_v"]} ?v' if p['direction_v'] == 'out' else f'?v :{p["link_v"]} ?a'
            self.assertIn('{ ' + f'{lu} . {lv} . ?u :{p["inv"]} ?v' + ' }', g['violators'])

    def test_the_answer_driver_is_not_repeated_in_the_projections(self):
        plan = G.Compiler(guarded=True).compile(UCQ, ['#a'])
        r = G.Renderer()
        q = r.query(UCQ, plan, 1)
        union = ' UNION '.join('{ ' + ' . '.join(r.pattern(a) for a in sorted(c)) + ' }' for c in UCQ)
        self.assertGreaterEqual(q.count('GROUP BY'), 4)
        self.assertEqual(q.count(f'{{ SELECT DISTINCT ?a WHERE {{ {union} }} }}'), 1)

    def test_the_guarded_plan_is_exact_outside_the_violators(self):
        plan = G.Compiler(guarded=True).compile(UCQ, ['#a'])
        self.assertEqual(inverted_of(plan), {'S1', 'S2'})
        guard = G.guard_of(UCQ, inverted_of(plan))
        rng = random.Random(7)
        individuals = ['i0', 'i1', 'i2', 'i3']
        checked = flagged = 0
        for _ in range(60):
            candidates = [(p, (x, y)) for p in ('L', 'M', 'S1', 'S2') for x in individuals for y in individuals]
            facts = rng.sample(candidates, rng.randint(6, 11))
            prob = {f: Fraction(rng.randint(1, 9), 10) for f in facts}
            present = set(facts)
            bad = violators(guard, present)
            flagged += len(bad)
            for a in individuals:
                if a in bad:
                    continue
                exact = Fraction(0)
                for mask in range(1 << len(facts)):
                    world = {f for k, f in enumerate(facts) if mask >> k & 1}
                    if holds(UCQ, a, world):
                        w = Fraction(1)
                        for k, f in enumerate(facts):
                            w *= prob[f] if mask >> k & 1 else 1 - prob[f]
                        exact += w
                got = G.evaluate(plan, {'#a': a}, prob, individuals)
                self.assertEqual(got, exact, (a, sorted(facts)))
                checked += exact > 0
        self.assertGreater(checked, 20)
        self.assertGreater(flagged, 0)


def rule(body, head):
    return ([(p, tuple(a)) for p, a in body], (head[0], tuple(head[1])))


class TestScale(unittest.TestCase):
    SUBCLASSES = [rule([(f'B{i}', 'x')], ('A', 'x')) for i in range(400)]

    def test_a_rewriting_of_single_atoms_has_no_cap(self):
        ucq, st = G.T.Unfolder(self.SUBCLASSES).unfold('A', 1, **G.CAPS)
        self.assertEqual((st, len(ucq)), ('bounded', 401))
        d = tempfile.mkdtemp()
        try:
            fam = os.path.join(d, 'data', 'big')
            os.makedirs(fam)
            with open(os.path.join(fam, 'rules.json'), 'w') as fh:
                json.dump([dict(body=[[p, list(a)] for p, a in b], head=[h[0], list(h[1])])
                           for b, h in self.SUBCLASSES], fh)
            with open(os.path.join(fam, 'tbox.ttl'), 'w') as fh:
                fh.write('@prefix : <http://ex.org/o#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n')
                fh.writelines(f':B{i} rdfs:subClassOf :A .\n' for i in range(400))
            plans = G.build_family(fam, os.path.join(d, 'out'), False)
            a = plans['relations']['A']
            self.assertEqual((a['plan'], a['level'], len(a['atoms'])), ('safe', 'L0', 401))
            with open(os.path.join(d, 'out', a['plan_file'])) as fh:
                lifted = json.load(fh)['plan']
            self.assertEqual((lifted['k'], len(lifted['c'])), ('or', 401))
        finally:
            shutil.rmtree(d)

    def test_caps_count_steps(self):
        rules = [rule([('R', 'xy'), ('R', 'yz')], ('R', 'xz'))]
        caps = dict(max_depth=40, max_atoms=60, max_cqs=10 ** 6, steps=30000)
        runs = [G.T.Unfolder(rules).unfold('R', 2, **caps) for _ in range(3)]
        self.assertEqual(runs[0][1], 'not-stable')
        self.assertTrue(all(r == runs[0] for r in runs))

    def test_indexed_minimize_is_the_minimize_of_all_pairs(self):
        def all_pairs(ucq, canon, core, hom):
            ucq = list({canon(core(c)) for c in ucq})
            return [c for i, c in enumerate(ucq) if not any(j != i and hom(d, c) and not (hom(c, d) and j > i)
                                                           for j, d in enumerate(ucq))]
        rng = random.Random(3)
        terms = ['#a', '?x', '?y', '?z']
        for _ in range(300):
            ucq = [frozenset((rng.choice('PQR'), (rng.choice(terms), rng.choice(terms)))
                             for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(1, 12))]
            self.assertEqual(G.PL.minimize(ucq), all_pairs(ucq, G.PL.canon, G.PL.core, G.PL.hom))
            self.assertEqual(G.minimize(ucq), sorted(all_pairs(ucq, G.canon, G.core, G.hom), key=lambda c: sorted(c)))


def unfolded_bottom(rules, max_depth=40):
    """The groups of bottom by their definition: unfold the rewriting of bottom, split it into
    components by shared relations, decide their safety. None when the unfolding does not end or the assertion that
    every bottom rule lies in exactly one group fails."""
    U = G.T.Unfolder(rules)
    bot_rules = [i for i, (b, h) in enumerate(rules) if h[0] == G.BOT]
    start = [frozenset((rr, tuple('?' + v for v in a)) for rr, a in rules[i][0]) for i in bot_rules]
    bot_ucq, finite = G.unfold_from(U, start, max_depth) if start else ([], True)
    if not finite: return None, bot_ucq
    comps = G.components(list(bot_ucq), lambda a, b: bool({x[0] for x in a} & {x[0] for x in b}))
    groups = []
    for k, cqs in enumerate(sorted(comps, key=lambda cs: sorted({x[0] for c in cs for x in c}))):
        s, _ = G.T.ucq_safety(cqs)
        relset = sorted({x[0] for c in cqs for x in c})
        members = [i for i in bot_rules if {a[0] for a in rules[i][0]} & set(relset)]
        groups.append(dict(id=f'G{k + 1}', relations=relset, safe=s == 'safe', bot_rules=members))
    if sorted(i for g in groups for i in g['bot_rules']) != sorted(bot_rules): return None, bot_ucq
    return groups, bot_ucq


def new_bottom(rules):
    U = G.T.Unfolder(rules)
    dep = defaultdict(set)
    for body, head in rules:
        if head[0] != G.BOT:
            for a in body: dep[head[0]].add(a[0])

    def reach(r):
        seen, st = {r}, [r]
        while st:
            u = st.pop()
            for v in dep[u]:
                if v not in seen: seen.add(v); st.append(v)
        return seen
    cache = {}

    def rewriting(r, ar):
        if r not in cache: cache[r] = U.unfold(r, ar, **G.CAPS)
        return cache[r]
    groups, chase, notes = G.bottom_groups(rules, U, rewriting, reach)
    return groups, chase, notes, rewriting


def random_rules(seed):
    rng = random.Random(seed)
    C = [f'C{i}' for i in range(rng.randint(3, 6))]
    R = [f'R{i}' for i in range(rng.randint(1, 3))]
    c, r = (lambda: rng.choice(C)), (lambda: rng.choice(R))
    shapes = [(6, lambda: ([(c(), 'x')], (c(), 'x'))), (3, lambda: ([(r(), 'xy')], (c(), 'x'))),
              (3, lambda: ([(r(), 'xy')], (c(), 'y'))), (2, lambda: ([(r(), 'xy')], (r(), 'xy'))),
              (2, lambda: ([(r(), 'xy')], (r(), 'yx'))), (2, lambda: ([(r(), 'xy'), (c(), 'y')], (c(), 'x'))),
              (1, lambda: ([(c(), 'x'), (c(), 'x')], (c(), 'x'))),
              (1, lambda: ([(c(), 'x'), (r(), 'xy'), (c(), 'y')], (c(), 'x'))),
              (1, lambda: ([(r(), 'xy'), (r(), 'yz')], (r(), 'xz'))), (1, lambda: ([(r(), 'xx')], (c(), 'x')))]
    bots = [(6, lambda: [(c(), 'x'), (c(), 'x')]), (1, lambda: [(r(), 'xy'), (r(), 'xy')]), (1, lambda: [(r(), 'xx')]),
            (1, lambda: (lambda p: [(p, 'xy'), (p, 'yx')])(r())), (1, lambda: [(c(), 'x'), (r(), 'xy')]),
            (1, lambda: [(c(), 'x'), (r(), 'xy'), (c(), 'y')])]

    def pick(lst):
        k = rng.uniform(0, sum(w for w, _ in lst))
        for w, f in lst:
            k -= w
            if k <= 0: return f()
        return lst[-1][1]()
    out = []
    for _ in range(rng.randint(3, 12)):
        b, h = pick(shapes)
        if not (len(b) == 1 and b[0] == h): out.append(rule(b, h))
    return out + [rule(pick(bots), ('Bot', '')) for _ in range(rng.randint(1, 4))]


class TestConditioning(unittest.TestCase):
    def test_impossible_proofs_require_conditioning_even_with_other_bottom_rules(self):
        base = [rule([('Library', 'x')], ('Building', 'x')),
                rule([('Library', 'x')], ('Organisation', 'x')),
                rule([('Building', 'x'), ('Organisation', 'x')], ('Bot', '')),
                rule([('Library', 'x')], ('Venue', 'x')),
                rule([('Stadium', 'x')], ('Venue', 'x'))]
        for extra in (False, True):
            with self.subTest(extra_bottom_rule=extra), tempfile.TemporaryDirectory() as d:
                rules = base + ([rule([('Stadium', 'x'), ('Closed', 'x')], ('Bot', ''))] if extra else [])
                with open(os.path.join(d, 'rules.json'), 'w') as fh:
                    json.dump([dict(body=[[p, list(a)] for p, a in b], head=[h[0], list(h[1])])
                               for b, h in rules], fh)
                with open(os.path.join(d, 'tbox.ttl'), 'w') as fh:
                    fh.write('@prefix : <http://ex.org/o#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . '
                             '@prefix owl: <http://www.w3.org/2002/07/owl#> .\n'
                             ':Library rdfs:subClassOf :Building, :Organisation, :Venue .\n'
                             ':Building owl:disjointWith :Organisation . :Stadium rdfs:subClassOf :Venue .\n')
                    if extra:
                        fh.write(':Stadium owl:disjointWith :Closed .\n')
                plans = G.build_family(d, os.path.join(d, 'plans'), False)
                venue = plans['relations']['Venue']
                self.assertTrue(plans['relations']['Library']['unsatisfiable'])
                self.assertEqual(venue['bottom_cqs'], 1)
                self.assertTrue(venue.get('condition_on_lineage', False))
                self.assertFalse(plans['relations']['Stadium'].get('condition_on_lineage', False))
                self.assertIn('Venue', plans['record'])
                self.assertIn('Library', plans['record'])
                touched = [g for g in plans['groups'] if g['id'] in venue['touched_groups']]
                self.assertEqual(any(g['bot_rules'] for g in touched), extra)


class TestConstants(unittest.TestCase):
    def test_constant_rules_and_their_dependents_use_lineage(self):
        from regression_fixtures import write_case
        for name, expected in [('constant-head', ['R', 'B']), ('constant-body', ['A', 'B'])]:
            with self.subTest(family=name), tempfile.TemporaryDirectory() as d:
                plans = write_case(d, name)
                for relation in expected:
                    info = plans['relations'][relation]
                    self.assertEqual(info['plan'], 'lineage')
                    self.assertIn('constants', info['fallback'])
                    self.assertNotIn('plan_file', info)
                    for scope in ['record', 'record_plans', 'record_plans_lazy_guarded']:
                        self.assertIn(relation, plans[scope])
                if name == 'constant-head':
                    self.assertEqual(plans['relations']['V']['plan'], 'safe')
                    self.assertIn('A', plans['record_plans'])

    def test_constant_conflicts_keep_their_full_dependency_scope(self):
        from regression_fixtures import write_case
        for name in ['constant-bottom', 'constant-chain-bottom']:
            with self.subTest(family=name), tempfile.TemporaryDirectory() as d:
                plans = write_case(d, name)
                group, = plans['groups']
                self.assertTrue(group['coarse'])
                self.assertFalse(group['safe'])
                self.assertEqual(group['bot_rules'], plans['bot_rules'])
                self.assertIn(group['id'], plans['relations']['R']['touched_groups'])
                self.assertFalse(any(r.get('unsatisfiable') for r in plans['relations'].values()))
                self.assertTrue(set(group['relations']) <= set(plans['record']))


class TestBottom(unittest.TestCase):
    FAMILIES = {
        # A ⊓ B ⊑ ⊥ with C ⊑ A, C ⊑ B (C killed) and R's domain under A and its range under B
        'killed class': [rule([('C', 'x')], ('A', 'x')), rule([('C', 'x')], ('B', 'x')),
                         rule([('D', 'x')], ('A', 'x')), rule([('R', 'xy')], ('A', 'x')),
                         rule([('R', 'xy')], ('B', 'y')), rule([('E', 'x')], ('B', 'x')),
                         rule([('A', 'x'), ('B', 'x')], ('Bot', ''))],
        # C is killed and its rewriting holds D(x) ∧ E(x), which is then a CQ of bottom of its own
        'killed class with a conjunction': [rule([('C', 'x')], ('A', 'x')), rule([('C', 'x')], ('B', 'x')),
                                            rule([('D', 'x'), ('E', 'x')], ('C', 'x')), rule([('F', 'x')], ('A', 'x')),
                                            rule([('A', 'x'), ('B', 'x'), ('G', 'x')], ('Bot', '')),
                                            rule([('A', 'x'), ('B', 'x')], ('Bot', ''))],
        # irreflexive, asymmetric and disjoint properties, and a body of three atoms
        'properties': [rule([('S', 'xy')], ('R', 'yx')), rule([('T', 'xy')], ('R', 'xy')),
                       rule([('R', 'xy')], ('A', 'x')), rule([('U', 'xy')], ('B', 'y')), rule([('R', 'xx')], ('Bot', '')),
                       rule([('R', 'xy'), ('R', 'yx')], ('Bot', '')), rule([('S', 'xy'), ('U', 'xy')], ('Bot', '')),
                       rule([('A', 'x'), ('U', 'xy'), ('B', 'y')], ('Bot', '')),
                       rule([('C', 'x'), ('D', 'x')], ('Bot', ''))],
        # an existential on the left: the rewriting of A has a CQ of two atoms, so the rule is unfolded explicitly
        'existential': [rule([('R', 'xy'), ('C', 'y')], ('A', 'x')), rule([('S', 'xy')], ('R', 'xy')),
                        rule([('D', 'x')], ('C', 'x')), rule([('E', 'x')], ('B', 'x')), rule([('R', 'xy')], ('E', 'y')),
                        rule([('A', 'x'), ('B', 'x')], ('Bot', ''))],
    }

    def assert_unfolded(self, rules, name):
        unfolded, bot_ucq = unfolded_bottom(rules)
        if unfolded is None: return False
        groups, chase, notes, rewriting = new_bottom(rules)
        self.assertEqual(notes, [], name)
        self.assertEqual(groups, unfolded, name)
        arity = {p: len(a) for b, h in rules for p, a in b + [h] if p != G.BOT}
        for r in sorted(arity):
            ucq, st = rewriting(r, arity[r])
            for c in ucq:
                self.assertEqual(chase.bottom(c), any(G.PL.hom(b, c) for b in bot_ucq), (name, r, sorted(c)))
        return True

    def test_hand_made_families(self):
        for name, rules in self.FAMILIES.items():
            self.assertTrue(self.assert_unfolded(rules, name), name)

    def test_random_families(self):
        compared = 0
        for seed in range(150):
            rules = random_rules(seed)
            unfolded, _ = unfolded_bottom(rules, max_depth=6)
            if unfolded is not None:
                compared += self.assert_unfolded(rules, f'seed {seed}')
        self.assertGreater(compared, 100)

    def test_an_unbounded_rewriting_gives_a_coarse_group(self):
        rules = [rule([('R', 'xy'), ('R', 'yz')], ('R', 'xz')), rule([('S', 'xy')], ('R', 'xy')),
                 rule([('A', 'x'), ('R', 'xy'), ('B', 'y')], ('Bot', '')), rule([('C', 'x'), ('D', 'x')], ('Bot', ''))]
        groups, chase, notes, _ = new_bottom(rules)
        self.assertEqual(len(notes), 1)
        coarse = [g for g in groups if g.get('coarse')]
        self.assertEqual(len(coarse), 1)
        self.assertFalse(coarse[0]['safe'])
        self.assertEqual(coarse[0]['bot_rules'], [2])
        _, partial = unfolded_bottom(rules, max_depth=6)
        for c in partial:
            syms = {p for p, _ in c}
            self.assertTrue(any(syms <= set(g['relations']) for g in groups), sorted(c))
        self.assertIn((['C', 'D'], True, [3]), [(g['relations'], g['safe'], g['bot_rules']) for g in groups])


class TestPlanCheck(unittest.TestCase):
    def test_tbox_is_required_even_when_rules_exist(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, 'rules.json'), 'w') as fh:
                json.dump([dict(body=[['A', ['x']]], head=['B', ['x']])], fh)
            with self.assertRaisesRegex(ValueError, 'TBox is required'):
                G.build_family(root, os.path.join(root, 'out'), False)

    def test_rules_are_derived_only_from_tbox(self):
        with tempfile.TemporaryDirectory() as root:
            family = self.family(root, 'authoritative', '1/2')
            with open(os.path.join(family, 'rules.json'), 'w') as fh:
                fh.write('unrelated invalid file')
            out = os.path.join(root, 'out')
            plans = G.build_family(family, out, True)
            self.assertEqual(set(plans['relations']), {'A', 'B'})
            with open(os.path.join(out, 'rules.json')) as fh:
                rules = json.load(fh)
            self.assertEqual(rules[0]['head'][0], 'B')
            self.assertTrue(os.path.isfile(os.path.join(out, 'rules.jena')))

    def family(self, root, name, expected):
        family = os.path.join(root, name)
        os.makedirs(os.path.join(family, 'one'))
        with open(os.path.join(family, 'rules.json'), 'w') as fh:
            json.dump([dict(body=[['A', ['x']]], head=['B', ['x']])], fh)
        with open(os.path.join(family, 'tbox.ttl'), 'w') as fh:
            fh.write('@prefix : <http://ex.org/o#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . '
                     ':A rdfs:subClassOf :B .')
        with open(os.path.join(family, 'one', 'truth.json'), 'w') as fh:
            json.dump(dict(abox=[dict(fact=['A', 'a'], prob='1/2')],
                           facts=[dict(fact=['B', 'a'], pr=expected)]), fh)
        return family

    def test_check_accepts_matching_answers(self):
        with tempfile.TemporaryDirectory() as root:
            self.family(os.path.join(root, 'data'), 'valid', '1/2')
            result = subprocess.run([sys.executable, G.__file__, os.path.join(root, 'data'),
                                     os.path.join(root, 'plans'), '--check'],
                                    capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('1/1 plan values agree', result.stdout)

    def test_check_reports_all_failing_families_and_exits_nonzero(self):
        with tempfile.TemporaryDirectory() as root:
            for name in ['first', 'second']:
                self.family(os.path.join(root, 'data'), name, '0')
            result = subprocess.run([sys.executable, G.__file__, os.path.join(root, 'data'),
                                     os.path.join(root, 'plans'), '--check'],
                                    capture_output=True, text=True, timeout=30)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout.count('MISMATCH'), 2)
            for name in ['first', 'second']:
                self.assertIn(name + ': 1 plan values differ', result.stderr)

    def test_build_family_rejects_a_failed_check(self):
        with tempfile.TemporaryDirectory() as root:
            family = self.family(root, 'invalid', '0')
            with self.assertRaises(G.PlanCheckError):
                G.build_family(family, os.path.join(root, 'plans'), True)


if __name__ == '__main__':
    unittest.main()
