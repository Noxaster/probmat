# -*- coding: utf-8 -*-
"""
ProbMat small synthetic dataset: the TBoxes, hand-written ABoxes and random ABox specs of the 10 families
======================================================================================================
- Each family has one TBox that covers one kind of reasoning; the mixed family puts all four plans into one TBox.
- TBoxes are written in a small description language. tbox_rules() translates them into rules, and build.py
  also writes them as OWL Turtle.
  Left-hand class expressions:  'Name' | 'Thing' | ('some', R, ce) | ('and', [ce...]) | ('or', [ce...])
  Right-hand class expressions: 'Name' | ('all', R, ce) | ('and', [ce...]) | ('not', left ce) | ('max0', R)
  Axioms: ('sub', left, right) ('subprop', R, S) ('inv', R, S) ('dom', R, C) ('rng', R, C) ('sym', R) ('trans', R)
          ('asym', R) ('irr', R) ('chain', [R1, ..., Rn], S) ('disj', left, left) ('pdisj', R, S)
- Rules: (list of body atoms, head atom). An atom is (relation, tuple of variables); the head of a ⊥ rule is ('Bot', ()).
- Facts: (relation, individuals...). In an ABox, the last item of every fact is its probability as a string;
  '1' marks a certain fact.
- plans: the expected plan of each relation (safe / guarded / lineage / closure); unlisted relations are safe.
  build.py checks every relation against the classifier of probmat_tbox_lib. groups: the expected groups of ⊥ and
  their safety. guards: the guard L(a,u) ∧ L(a,v) ∧ S(u,v).
- checks: exact values and lineages computed by hand; build.py verifies each one and
  exits on a mismatch.
"""
BOT = 'Bot'
FAMILIES = []


# ---------------------------------------------------------------- description language -> rules
class _Vars:
    def __init__(self): self.n = 0
    def fresh(self):
        self.n += 1
        return f'v{self.n}'


def lhs_bodies(ce, x, vg):
    if isinstance(ce, str):
        return [[]] if ce == 'Thing' else [[(ce, (x,))]]
    k = ce[0]
    if k == 'some':
        y = vg.fresh()
        return [[(ce[1], (x, y))] + b for b in lhs_bodies(ce[2], y, vg)]
    if k == 'and':
        alts = [[]]
        for part in ce[1]:
            sub = lhs_bodies(part, x, vg)
            alts = [a + b for a in alts for b in sub]
        return alts
    if k == 'or':
        return [b for part in ce[1] for b in lhs_bodies(part, x, vg)]
    raise ValueError(f'unsupported left-hand class expression {ce!r}')


def rhs_heads(ce, x, vg):
    if isinstance(ce, str):
        return [] if ce == 'Thing' else [([], (ce, (x,)))]
    k = ce[0]
    if k == 'all':
        y = vg.fresh()
        return [([(ce[1], (x, y))] + extra, head) for extra, head in rhs_heads(ce[2], y, vg)]
    if k == 'and':
        return [h for part in ce[1] for h in rhs_heads(part, x, vg)]
    if k == 'not':
        return [(b, (BOT, ())) for b in lhs_bodies(ce[1], x, vg)]
    if k == 'max0':
        y = vg.fresh()
        return [([(ce[1], (x, y))], (BOT, ()))]
    raise ValueError(f'unsupported right-hand class expression {ce!r}')


def axiom_rules(ax):
    k, vg, out = ax[0], _Vars(), []
    if k == 'sub':
        for body in lhs_bodies(ax[1], 'x', vg):
            for extra, head in rhs_heads(ax[2], 'x', vg):
                if not body + extra: raise ValueError('axioms of the form ⊤ ⊑ B are not supported')
                out.append((body + extra, head))
    elif k == 'subprop': out.append(([(ax[1], ('x', 'y'))], (ax[2], ('x', 'y'))))
    elif k == 'inv':
        out.append(([(ax[1], ('x', 'y'))], (ax[2], ('y', 'x'))))
        out.append(([(ax[2], ('x', 'y'))], (ax[1], ('y', 'x'))))
    elif k == 'dom': out.append(([(ax[1], ('x', 'y'))], (ax[2], ('x',))))
    elif k == 'rng': out.append(([(ax[1], ('x', 'y'))], (ax[2], ('y',))))
    elif k == 'sym': out.append(([(ax[1], ('x', 'y'))], (ax[1], ('y', 'x'))))
    elif k == 'trans': out.append(([(ax[1], ('x', 'y')), (ax[1], ('y', 'z'))], (ax[1], ('x', 'z'))))
    elif k == 'asym': out.append(([(ax[1], ('x', 'y')), (ax[1], ('y', 'x'))], (BOT, ())))
    elif k == 'irr': out.append(([(ax[1], ('x', 'x'))], (BOT, ())))
    elif k == 'chain':
        vs = [f'x{i}' for i in range(len(ax[1]) + 1)]
        out.append(([(r, (vs[i], vs[i + 1])) for i, r in enumerate(ax[1])], (ax[2], (vs[0], vs[-1]))))
    elif k == 'disj':
        for b1 in lhs_bodies(ax[1], 'x', vg):
            for b2 in lhs_bodies(ax[2], 'x', vg):
                out.append((b1 + b2, (BOT, ())))
    elif k == 'pdisj': out.append(([(ax[1], ('x', 'y')), (ax[2], ('x', 'y'))], (BOT, ())))
    else: raise ValueError(f'unknown axiom {ax!r}')
    return out


def tbox_rules(axioms):
    rules = []
    for ax in axioms:
        for r in axiom_rules(ax):
            if r not in rules: rules.append(r)
    return rules


def signature(axioms):
    """(classes, properties): the names used in the axioms, for the declarations in the Turtle file."""
    cls, props = set(), set()

    def ce(e):
        if isinstance(e, str):
            if e != 'Thing': cls.add(e)
            return
        k = e[0]
        if k in ('some', 'all'): props.add(e[1]); ce(e[2])
        elif k in ('and', 'or'):
            for p in e[1]: ce(p)
        elif k == 'not': ce(e[1])
        elif k == 'max0': props.add(e[1])
    for ax in axioms:
        k = ax[0]
        if k in ('sub', 'disj'): ce(ax[1]); ce(ax[2])
        elif k in ('subprop', 'inv', 'pdisj'): props.update(ax[1:3])
        elif k in ('dom', 'rng'): props.add(ax[1]); cls.add(ax[2])
        elif k in ('sym', 'trans', 'asym', 'irr'): props.add(ax[1])
        elif k == 'chain': props.update(ax[1]); props.add(ax[2])
    return cls, props


# ---------------------------------------------------------------- families and instances
def family(name, title, axioms, instances, random_specs=(), plans=None, groups=None, guards=(), note=''):
    FAMILIES.append(dict(name=name, title=title, axioms=axioms, instances=list(instances),
                         random=list(random_specs), plans=plans or {}, groups=groups,
                         guards=list(guards), note=note))


def inst(name, facts, note='', checks=()):
    return dict(name=name, facts=facts, note=note, checks=list(checks))


def rnd(count, pools, schema, n_uncertain, n_certain=(0, 1), prefix='random'):
    return dict(count=count, pools=pools, schema=schema, n_uncertain=n_uncertain,
                n_certain=n_certain, prefix=prefix)


# ---------------- running: a chain, an existential and a disjointness
_w, _l1, _l2, _r = ('worksAt', 'alice', 'uni'), ('locatedIn', 'uni', 'dublin'), \
    ('locatedIn', 'uni', 'ireland'), ('Retired', 'alice')
_E = [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]
family(
    'running', 'A chain of length 2, ∃worksIn.⊤ ⊑ Employed, '
               'and Employed disjoint with Retired',
    axioms=[('chain', ['worksAt', 'locatedIn'], 'worksIn'),
            ('sub', ('some', 'worksIn', 'Thing'), 'Employed'),
            ('disj', 'Employed', 'Retired')],
    groups=[dict(relations={'Employed', 'Retired', 'worksIn', 'worksAt', 'locatedIn'}, safe=False)],
    instances=[
        inst('paper', [_w + ('0.9',), _l1 + ('0.8',), _l2 + ('0.7',), _r + ('0.3',)],
             note='Alice works at a university located in two places and may be retired.',
             checks=[('pr', ('Employed', 'alice'), '423/500'),
                     ('pr', ('worksIn', 'alice', 'dublin'), '18/25'),
                     ('pr', ('worksIn', 'alice', 'ireland'), '63/100'),
                     ('pr_bot', None, '1269/5000'),
                     ('pr_cons', None, '3731/5000'),
                     ('pr_cond', ('Employed', 'alice'), '2961/3731'),
                     ('lineage_uncertain', ('Employed', 'alice'), [[_w, _l1], [_w, _l2]]),
                     ('lineage_uncertain', BOT, [[_w, _l1, _r], [_w, _l2, _r]])]),
        inst('prop-hard',
             [('Retired', f'x{i}', '0.5') for i in (1, 2, 3)] +
             [('locatedIn', f'y{j}', 'c', '0.5') for j in (1, 2, 3)] +
             [('worksAt', f'x{i}', f'y{j}', '1') for i, j in _E] +
             [('worksAt', 'a', 'y1', '1')],
             note='A reduction instance I_0 for the bipartite 2-DNF with the edges '
                  '(1,1) (1,2) (2,2) (2,3) (3,3). All worksAt facts are certain. The fresh individual a is joined '
                  'to y1 only, so the lineage of Employed(a) is L_1.',
             checks=[('lineage_uncertain', BOT,
                      [[('Retired', f'x{i}'), ('locatedIn', f'y{j}', 'c')] for i, j in _E]),
                     ('lineage_uncertain', ('Employed', 'a'), [[('locatedIn', 'y1', 'c')]])]),
    ],
    random_specs=[rnd(3, {'P': ['p1', 'p2', 'p3'], 'O': ['o1', 'o2'], 'C': ['c1', 'c2']},
                      [('worksAt', 'P', 'O'), ('locatedIn', 'O', 'C'), ('Retired', 'P'),
                       ('worksIn', 'P', 'C'), ('Employed', 'P')], (11, 13))])

# ---------------- safe: every relation has a safe plan
family(
    'safe', 'Relations with safe plans only: single-atom rewritings, a chain of length 2, star-shaped CQs, '
            'a shared separator, and ∀ on the right',
    axioms=[('sub', 'GradStudent', 'Student'), ('sub', 'Student', 'Person'),
            ('sub', 'TA', 'Student'), ('sub', 'TA', 'Employee'), ('sub', 'Employee', 'Person'),
            ('sub', 'Professor', 'Employee'),
            ('dom', 'advises', 'Professor'), ('rng', 'advises', 'Student'),
            ('inv', 'advises', 'advisedBy'), ('subprop', 'advises', 'knows'), ('sym', 'knows'),
            ('sub', ('and', ['Student', 'Employee']), 'WorkingStudent'),
            ('sub', ('some', 'teaches', 'Course'), 'Teacher'),
            ('sub', ('some', 'teaches', 'Seminar'), 'Teacher'),
            ('sub', ('some', 'supervises', ('and', ['Project', ('some', 'fundedBy', 'Thing')])), 'Manager'),
            ('chain', ['memberOf', 'unitOf'], 'affiliatedWith'),
            ('sub', ('some', 'affiliatedWith', 'Thing'), 'Affiliated'),
            ('sub', 'Expert', 'Consultant'), ('sub', ('some', 'mentors', 'Expert'), 'Consultant'),
            ('sub', 'Professor', ('all', 'teaches', 'Lecture')), ('sub', 'Lecture', 'Event')],
    instances=[
        inst('self-loop',
             [('advises', 't1', 't1', '0.6'), ('advises', 't1', 's1', '0.5'), ('advisedBy', 's2', 't1', '0.4'),
              ('Student', 't1', '0.3'), ('mentors', 'e1', 'e1', '0.4'), ('Expert', 'e1', '0.7'),
              ('mentors', 'e1', 'e2', '0.5'), ('Expert', 'e2', '0.6'), ('knows', 't1', 't1', '0.2'),
              ('memberOf', 'm1', 'm1', '0.5'), ('unitOf', 'm1', 'o1', '0.6'),
              ('memberOf', 'm1', 'u1', '0.7'), ('unitOf', 'u1', 'o1', '0.4')],
             note='A CQ variable takes the value of the constant itself. advises(t1,t1) matches both conjuncts '
                  'of WorkingStudent(t1), and mentors(e1,e1) ∧ Expert(e1) shares a fact with Expert(e1). A plan '
                  'that groups by the variable has to treat y = a separately.'),
        inst('asserted-derived',
             [('Person', 'p1', '0.5'), ('Student', 'p1', '0.6'), ('GradStudent', 'p1', '0.3'),
              ('TA', 'p2', '0.4'), ('Employee', 'p2', '0.5'), ('Student', 'p2', '0.2'),
              ('Teacher', 't1', '0.2'), ('teaches', 't1', 'k1', '0.9'), ('Course', 'k1', '0.8'),
              ('affiliatedWith', 'm1', 'o1', '0.4'), ('memberOf', 'm1', 'u1', '0.6'), ('unitOf', 'u1', 'o1', '0.7'),
              ('Lecture', 'l1', '0.5'), ('teaches', 'pr1', 'l1', '0.6'), ('Professor', 'pr1', '0.7')],
             note='Asserted facts that are also derived: their probabilities exceed the annotated values.',
             checks=[('pr', ('Person', 'p1'), '43/50')]),
        inst('certain-facts',
             [('Course', 'k1', '1'), ('Course', 'k2', '1'), ('teaches', 't1', 'k1', '0.5'),
              ('teaches', 't1', 'k2', '0.5'), ('Seminar', 'k2', '0.4'),
              ('Project', 'j1', '1'), ('supervises', 'm1', 'j1', '0.7'), ('fundedBy', 'j1', 'f1', '0.6'),
              ('fundedBy', 'j1', 'f2', '0.6'), ('memberOf', 'p1', 'u1', '1'), ('unitOf', 'u1', 'o1', '0.5'),
              ('unitOf', 'u1', 'o2', '0.5'), ('Professor', 'pr1', '1'), ('teaches', 'pr1', 'l1', '0.8'),
              ('advises', 'pr1', 's1', '1')],
             note='Certain facts (probability 1) mixed with uncertain facts. A plan has to count certain facts '
                  'separately, since log(1-1) is undefined.'),
        inst('shared-separator',
             [('teaches', 't1', 'k1', '0.9'), ('Course', 'k1', '0.5'), ('Seminar', 'k1', '0.5'),
              ('teaches', 't1', 'k2', '0.6'), ('Seminar', 'k2', '0.7'), ('Course', 'k3', '0.6'),
              ('teaches', 't2', 'k3', '0.4'), ('teaches', 't2', 'k1', '0.3'),
              ('supervises', 'm1', 'j1', '0.8'), ('Project', 'j1', '0.6'), ('fundedBy', 'j1', 'f1', '0.5'),
              ('fundedBy', 'j1', 'f2', '0.4'), ('supervises', 'm1', 'j2', '0.7'), ('Project', 'j2', '0.5'),
              ('fundedBy', 'j2', 'f1', '0.6')],
             note='Two CQs share a separator (Course and Seminar for Teacher), and a star-shaped CQ has leaves '
                  '(Manager).'),
    ],
    random_specs=[rnd(3, {'T': ['p1', 'p2', 'p3'], 'K': ['k1', 'k2'], 'J': ['j1', 'j2'], 'U': ['u1', 'u2'],
                          'O': ['o1'], 'F': ['f1', 'f2']},
                      [('advises', 'T', 'T'), ('advisedBy', 'T', 'T'), ('Student', 'T'), ('Employee', 'T'),
                       ('TA', 'T'), ('GradStudent', 'T'), ('Professor', 'T'), ('knows', 'T', 'T'),
                       ('teaches', 'T', 'K'), ('Course', 'K'), ('Seminar', 'K'), ('supervises', 'T', 'J'),
                       ('Project', 'J'), ('fundedBy', 'J', 'F'), ('memberOf', 'T', 'U'), ('unitOf', 'U', 'O'),
                       ('mentors', 'T', 'T'), ('Expert', 'T'), ('Person', 'T'), ('Lecture', 'K')], (12, 14))])

# ---------------- guarded: three kinds of inversion
_h1 = ([('isHeadOf', 'a', f'x{i}') for i in (1, 2)] + [('hasDepartment', f'x{i}', f'y{j}') for i in (1, 2) for j in (1, 2)]
       + [('isHeadOf', 'a', f'y{j}') for j in (1, 2)])
family(
    'guarded', 'Relations with an inversion (guarded plans): a domain and a range that meet under ∃, '
               'and a symmetric property under ∃',
    axioms=[('sub', ('some', 'isHeadOf', 'College'), 'Dean'),
            ('sub', ('some', 'isHeadOf', 'Department'), 'Chair'),
            ('sub', 'Dean', 'FullProfessor'), ('sub', 'Chair', 'FullProfessor'),
            ('dom', 'hasDepartment', 'College'), ('rng', 'hasDepartment', 'Department'),
            ('sub', ('some', 'owns', 'Asset'), 'Owner'),
            ('dom', 'tradedWith', 'Asset'), ('rng', 'tradedWith', 'Asset'),
            ('sub', ('some', 'manages', ('some', 'partnerOf', 'Thing')), 'PartnerManager'),
            ('sym', 'partnerOf')],
    plans={'FullProfessor': 'guarded', 'Owner': 'guarded', 'PartnerManager': 'guarded'},
    guards=[dict(relation='FullProfessor', link='isHeadOf', inv='hasDepartment'),
            dict(relation='Owner', link='owns', inv='tradedWith'),
            dict(relation='PartnerManager', link='manages', inv='partnerOf')],
    instances=[
        inst('guard-holds',
             [('isHeadOf', 'd1', 'c1', '0.9'), ('hasDepartment', 'c1', 'dep1', '0.8'),
              ('hasDepartment', 'c1', 'dep2', '0.7'), ('isHeadOf', 'd2', 'dep1', '0.6'),
              ('isHeadOf', 'd3', 'c2', '0.5'), ('College', 'c2', '0.4'),
              ('owns', 'o1', 'x1', '0.7'), ('tradedWith', 'x1', 'x2', '0.6'), ('owns', 'o2', 'x2', '0.5'),
              ('manages', 'm1', 'u1', '0.8'), ('partnerOf', 'u1', 'u2', '0.6'), ('manages', 'm2', 'u2', '0.7')],
             note='Nobody is linked to both ends of an inverted edge, so the guard holds for every individual.'),
        inst('guard-fails',
             [('isHeadOf', 'd1', 'c1', '0.9'), ('isHeadOf', 'd1', 'dep1', '0.8'),
              ('hasDepartment', 'c1', 'dep1', '0.7'), ('hasDepartment', 'c1', 'dep2', '0.6'),
              ('isHeadOf', 'd2', 'dep2', '0.5'), ('Department', 'dep1', '0.4'),
              ('owns', 'o1', 'x1', '0.7'), ('owns', 'o1', 'x2', '0.6'), ('tradedWith', 'x1', 'x2', '0.5'),
              ('manages', 'm1', 'u1', '0.6'), ('manages', 'm1', 'u2', '0.5'), ('partnerOf', 'u1', 'u2', '0.4')],
             note='d1, o1 and m1 violate their guards; d2 does not.'),
        inst('h1-fullprofessor', [f + (p,) for f, p in zip(_h1, ['0.9', '0.8', '0.7', '0.6', '0.5', '0.4', '0.3', '0.2'])],
             note='The inversion case: H1 embeds through isHeadOf(a,x_i), '
                  'hasDepartment(x_i,y_j) and isHeadOf(a,y_j).',
             checks=[('lineage_uncertain', ('FullProfessor', 'a'),
                      [[('isHeadOf', 'a', f'x{i}'), ('hasDepartment', f'x{i}', f'y{j}')] for i in (1, 2) for j in (1, 2)]
                      + [[('isHeadOf', 'a', f'y{j}'), ('hasDepartment', f'x{i}', f'y{j}')] for i in (1, 2) for j in (1, 2)]),
                     ('read_once', ('FullProfessor', 'a'), False)]),
        inst('self-loop',
             [('isHeadOf', 'a', 'u', '0.8'), ('hasDepartment', 'u', 'u', '0.5'), ('isHeadOf', 'a', 'w', '0.6'),
              ('College', 'w', '0.7'), ('tradedWith', 'x', 'x', '0.5'), ('owns', 'o', 'x', '0.6'),
              ('partnerOf', 'v', 'v', '0.4'), ('manages', 'm', 'v', '0.7')],
             note='The inverted edge is a self-loop: matches through two different individuals share no fact, so the '
                  'guard holds; the shattered plan treats u = v on its own.'),
        inst('certain-edge',
             [('isHeadOf', 'd1', 'c1', '0.9'), ('isHeadOf', 'd1', 'dep1', '0.8'), ('hasDepartment', 'c1', 'dep1', '1'),
              ('owns', 'o1', 'x1', '0.7'), ('owns', 'o1', 'x2', '0.6'), ('tradedWith', 'x1', 'x2', '1'),
              ('manages', 'm1', 'u1', '0.6'), ('manages', 'm1', 'u2', '0.5'), ('partnerOf', 'u1', 'u2', '1')],
             note='d1, o1 and m1 link to both ends of an inverted edge, but the edge is certain, so their guards hold.'),
    ],
    random_specs=[rnd(3, {'H': ['h1', 'h2'], 'N': ['n1', 'n2', 'n3'], 'A': ['x1', 'x2', 'x3']},
                      [('isHeadOf', 'H', 'N'), ('hasDepartment', 'N', 'N'), ('College', 'N'), ('Department', 'N'),
                       ('owns', 'H', 'A'), ('tradedWith', 'A', 'A'), ('Asset', 'A'), ('manages', 'H', 'N'),
                       ('partnerOf', 'N', 'N')], (12, 14))])

# ---------------- nesting: CQs that violate the star condition (nested guarded plans in Java, lineage in the reference)
_h0 = [('supervises', 'a', 'x1'), ('supervises', 'a', 'x2'), ('authored', 'x1', 'y1'), ('authored', 'x2', 'y1'),
       ('authored', 'x2', 'y2'), ('Paper', 'y1'), ('Paper', 'y2')]
family(
    'nesting', 'Nesting (lineage plans): ∃R.(∃S.C), a chain of length 3 between two constants, and a property '
               'defined by a chain under ∃; ∃R.(∃S.⊤) as the contrast',
    axioms=[('sub', ('some', 'supervises', ('some', 'authored', 'Paper')), 'SeniorResearcher'),
            ('chain', ['employs', 'assignedTo', 'locatedAt'], 'operatesAt'),
            ('chain', ['belongsTo', 'groupOf'], 'attachedTo'),
            ('sub', ('some', 'attachedTo', 'Lab'), 'LabMember'),
            ('sub', ('some', 'supervises', ('some', 'reviewed', 'Thing')), 'Mentor')],
    plans={'SeniorResearcher': 'lineage', 'operatesAt': 'lineage', 'LabMember': 'lineage'},
    instances=[
        inst('h0', [f + (p,) for f, p in zip(_h0, ['0.9', '0.8', '0.7', '0.6', '0.5', '0.4', '0.3'])],
             note='H0 embeds through supervises(a,x_i), authored(x_i,y_j) and Paper(y_j); the lineage contains '
                  'an induced path on four vertices.',
             checks=[('read_once', ('SeniorResearcher', 'a'), False)]),
        inst('tree',
             [('supervises', 'a', 'x1', '0.9'), ('supervises', 'a', 'x2', '0.8'), ('authored', 'x1', 'y1', '0.7'),
              ('authored', 'x2', 'y2', '0.6'), ('Paper', 'y1', '0.5'), ('Paper', 'y2', '0.4'),
              ('authored', 'x1', 'y3', '0.3'), ('Paper', 'y3', '0.2')],
             note='Tree-shaped data: the same nested relation has read-once lineage.',
             checks=[('read_once', ('SeniorResearcher', 'a'), True)]),
        inst('chain3',
             [('employs', 'a', 'x1', '0.9'), ('employs', 'a', 'x2', '0.8'), ('assignedTo', 'x1', 'y1', '0.7'),
              ('assignedTo', 'x2', 'y1', '0.6'), ('assignedTo', 'x2', 'y2', '0.5'), ('locatedAt', 'y1', 'b', '0.4'),
              ('locatedAt', 'y2', 'b', '0.3')],
             note='A chain of length 3 between two constants.',
             checks=[('read_once', ('operatesAt', 'a', 'b'), False)]),
        inst('chain-under-exists',
             [('belongsTo', 'a', 'x1', '0.9'), ('belongsTo', 'a', 'x2', '0.8'), ('groupOf', 'x1', 'y1', '0.7'),
              ('groupOf', 'x2', 'y1', '0.6'), ('groupOf', 'x2', 'y2', '0.5'), ('Lab', 'y1', '0.4'), ('Lab', 'y2', '0.3')],
             note='The chain-defined property attachedTo occurs in ∃attachedTo.Lab.',
             checks=[('read_once', ('LabMember', 'a'), False)]),
        inst('shared-certain',
             [('supervises', 'a', 'x1', '0.9'), ('supervises', 'a', 'x2', '0.8'), ('authored', 'x1', 'y1', '0.7'),
              ('authored', 'x2', 'y1', '0.6'), ('Paper', 'y1', '1'), ('authored', 'x2', 'y2', '0.5'),
              ('Paper', 'y2', '0.3')],
             note='x1 and x2 share y1, but Paper(y1) is certain, so the guard of the nested plan holds for a.'),
        inst('leaf-contrast',
             [('supervises', 'a', 'x1', '0.9'), ('supervises', 'a', 'x2', '0.8'), ('reviewed', 'x1', 'r1', '0.7'),
              ('reviewed', 'x2', 'r1', '0.6'), ('reviewed', 'x2', 'r2', '0.5'), ('authored', 'x1', 'y1', '0.4'),
              ('Paper', 'y1', '0.3')],
             note='The same shape as h0, but the inner variable is a leaf: Mentor is safe and its lineage is read-once.',
             checks=[('read_once', ('Mentor', 'a'), True)]),
    ],
    random_specs=[rnd(3, {'S': ['s1', 's2'], 'X': ['x1', 'x2', 'x3'], 'Y': ['y1', 'y2'], 'B': ['b1']},
                      [('supervises', 'S', 'X'), ('authored', 'X', 'Y'), ('Paper', 'Y'), ('reviewed', 'X', 'Y'),
                       ('employs', 'S', 'X'), ('assignedTo', 'X', 'Y'), ('locatedAt', 'Y', 'B'),
                       ('belongsTo', 'S', 'X'), ('groupOf', 'X', 'Y'), ('Lab', 'Y')], (12, 14))])

# ---------------- recursion: recursion other than transitive properties (lineage plans)
family(
    'recursion', 'Recursion other than transitive properties (lineage plans): ∃R.A ⊑ A, A ⊑ ∀R.A, a chain '
                 'through its own head, and a class that depends on a recursive relation',
    axioms=[('sub', ('some', 'dependsOn', 'Faulty'), 'Faulty'),
            ('sub', 'Infected', ('all', 'contacts', 'Infected')),
            ('subprop', 'parentOf', 'ancestorOf'), ('chain', ['ancestorOf', 'parentOf'], 'ancestorOf'),
            ('sub', ('some', 'ancestorOf', 'Famous'), 'FamousAncestor')],
    plans={'Faulty': 'lineage', 'Infected': 'lineage', 'ancestorOf': 'lineage', 'FamousAncestor': 'lineage'},
    instances=[
        inst('dependency-cycle',
             [('dependsOn', 'a', 'b', '0.9'), ('dependsOn', 'b', 'c', '0.8'), ('dependsOn', 'c', 'a', '0.7'),
              ('dependsOn', 'c', 'd', '0.6'), ('Faulty', 'd', '0.5'), ('Faulty', 'b', '0.3')],
             note='dependsOn has a cycle, and Faulty propagates backwards along the cycle.'),
        inst('contact-cycle',
             [('contacts', 'a', 'b', '0.9'), ('contacts', 'b', 'c', '0.8'), ('contacts', 'c', 'a', '0.7'),
              ('contacts', 'c', 'd', '0.6'), ('Infected', 'a', '0.5'), ('Infected', 'c', '0.4')],
             note='contacts has a cycle, and Infected propagates forwards along the edges.'),
        inst('ancestor-dag',
             [('parentOf', 'a', 'b', '0.9'), ('parentOf', 'b', 'c', '0.8'), ('parentOf', 'a', 'd', '0.7'),
              ('parentOf', 'd', 'c', '0.6'), ('parentOf', 'c', 'e', '0.5'), ('Famous', 'e', '0.4'),
              ('ancestorOf', 'b', 'e', '0.3')],
             note='A DAG with a diamond; ancestorOf(b,e) is asserted and also derived.'),
        inst('self-loop',
             [('dependsOn', 'a', 'a', '0.5'), ('Faulty', 'a', '0.4'), ('contacts', 'b', 'b', '0.6'),
              ('Infected', 'b', '0.3'), ('parentOf', 'c', 'c', '0.2'), ('Famous', 'c', '0.7')],
             note='Self-loops: rule instances whose body contains their own conclusion.'),
    ],
    random_specs=[rnd(3, {'V': ['a', 'b', 'c', 'd']},
                      [('dependsOn', 'V', 'V'), ('Faulty', 'V'), ('contacts', 'V', 'V'), ('Infected', 'V'),
                       ('parentOf', 'V', 'V'), ('Famous', 'V'), ('ancestorOf', 'V', 'V')], (11, 13))])

# ---------------- closure: transitive properties (closure plans)
family(
    'closure', 'Transitive properties (closure plans): undirected (symmetric and transitive) and directed; '
               'closure edges derived through a subproperty; a class that depends on the closure',
    axioms=[('sym', 'sameHomeTown'), ('trans', 'sameHomeTown'),
            ('trans', 'partOf'), ('subprop', 'directlyPartOf', 'partOf'),
            ('sub', ('some', 'partOf', 'Region'), 'InRegion')],
    plans={'sameHomeTown': 'closure', 'partOf': 'closure', 'InRegion': 'lineage'},
    instances=[
        inst('wheatstone',
             [('sameHomeTown', 's', 'u', '0.9'), ('sameHomeTown', 'u', 't', '0.8'), ('sameHomeTown', 's', 'v', '0.7'),
              ('sameHomeTown', 'v', 't', '0.6'), ('sameHomeTown', 'u', 'v', '0.5')],
             note='The Wheatstone bridge: all 5 edges stay in the core after the reductions, and the lineage of '
                  '(s,t) is not read-once.',
             checks=[('read_once', ('sameHomeTown', 's', 't'), False)]),
        inst('series-parallel',
             [('sameHomeTown', 's', 'a', '0.6'), ('sameHomeTown', 'a', 's', '0.5'), ('sameHomeTown', 'a', 't', '0.7'),
              ('sameHomeTown', 's', 't', '0.4'), ('sameHomeTown', 't', 'b', '0.8')],
             note='A series-parallel graph: s–a, asserted in both directions, is a pair of parallel edges, and the '
                  'whole graph reduces to a single edge.',
             checks=[('read_once', ('sameHomeTown', 's', 'b'), True)]),
        inst('cut-vertex',
             [('sameHomeTown', 'a', 'b', '0.9'), ('sameHomeTown', 'b', 'c', '0.8'), ('sameHomeTown', 'c', 'a', '0.7'),
              ('sameHomeTown', 'c', 'd', '0.6'), ('sameHomeTown', 'd', 'e', '0.5'), ('sameHomeTown', 'e', 'c', '0.4')],
             note='Two triangles meet at the cut vertex c, so the block-cut tree has two blocks.'),
        inst('directed-bridge',
             [('partOf', 's', 'a', '0.9'), ('partOf', 's', 'b', '0.8'), ('partOf', 'a', 't', '0.7'),
              ('partOf', 'b', 't', '0.6'), ('partOf', 'a', 'b', '0.5')],
             note='A directed bridge: the lineage of (s,t) is not read-once.',
             checks=[('read_once', ('partOf', 's', 't'), False)]),
        inst('directed-cycle',
             [('partOf', 'a', 'b', '0.9'), ('partOf', 'b', 'c', '0.8'), ('partOf', 'c', 'a', '0.7'),
              ('partOf', 'c', 'd', '0.6'), ('Region', 'd', '0.5'), ('Region', 'a', '0.4')],
             note='A directed cycle: every vertex on the cycle gets partOf(x,x).'),
        inst('subproperty-fed',
             [('directlyPartOf', 'a', 'b', '0.8'), ('directlyPartOf', 'b', 'c', '0.7'), ('partOf', 'a', 'c', '0.3'),
              ('partOf', 'c', 'd', '0.6'), ('Region', 'd', '0.5'), ('Region', 'c', '0.4'),
              ('directlyPartOf', 'd', 'e', '0.9')],
             note='Some closure edges come from a subproperty; partOf(a,c) is asserted and also derived.'),
    ],
    random_specs=[rnd(2, {'V': ['a', 'b', 'c', 'd', 'e']}, [('sameHomeTown', 'V', 'V')], (9, 11),
                      prefix='random-undirected'),
                  rnd(2, {'V': ['a', 'b', 'c', 'd', 'e']},
                      [('partOf', 'V', 'V'), ('directlyPartOf', 'V', 'V'), ('Region', 'V')], (10, 12),
                      prefix='random-directed')])

# ---------------- conditioning: groups of disjointness axioms
_rep = [('isTaughtBy', 'a0', 'x0'), ('isTaughtBy', 'a1', 'x1')] + \
       [('isTaughtBy', f'x{i}', f'y{j}') for i in (0, 1) for j in (0, 1)] + \
       [('isTaughtBy', 'y0', 'b0'), ('isTaughtBy', 'y1', 'b1')]
_mid = [('isTaughtBy', f'x{i}', f'y{j}') for i in (0, 1) for j in (0, 1)]
family(
    'conditioning', 'Conditioning on consistency: safe groups, an unsafe H1-shaped group, disjoint properties, '
                    'irreflexive and asymmetric properties, maximum cardinality 0, and complements',
    axioms=[('sub', 'Kitten', 'Cat'), ('sub', 'Cat', 'Pet'), ('sub', 'Dog', 'Pet'), ('disj', 'Cat', 'Dog'),
            ('sub', 'Cat', 'Animal'), ('sub', 'Human', 'Animal'),
            ('dom', 'isTaughtBy', 'Course'), ('rng', 'isTaughtBy', 'Person'), ('disj', 'Course', 'Person'),
            ('sub', 'Lecturer', 'Person'),
            ('pdisj', 'marriedTo', 'siblingOf'), ('irr', 'supervisorOf'), ('asym', 'guardianOf'),
            ('sub', 'Vegan', ('max0', 'eatsMeatDish')), ('sub', 'Robot', ('not', 'Human')),
            ('sub', ('some', 'plays', 'Thing'), 'Hobbyist')],
    groups=[dict(relations={'Cat', 'Dog', 'Kitten'}, safe=True),
            dict(relations={'Course', 'Person', 'Lecturer', 'isTaughtBy'}, safe=False),
            dict(relations={'marriedTo', 'siblingOf'}, safe=True),
            dict(relations={'supervisorOf'}, safe=True),
            dict(relations={'guardianOf'}, safe=True),
            dict(relations={'Vegan', 'eatsMeatDish'}, safe=True),
            dict(relations={'Robot', 'Human'}, safe=True)],
    instances=[
        inst('consistent',
             [('Cat', 'a', '0.6'), ('Kitten', 'b', '0.5'), ('Dog', 'c', '0.7'), ('plays', 'a', 'chess', '0.5'),
              ('isTaughtBy', 'k1', 'l1', '0.8'), ('Lecturer', 'l1', '0.6'), ('marriedTo', 'p', 'q', '0.5'),
              ('guardianOf', 'p', 'r', '0.6'), ('Human', 'h', '0.7'), ('Vegan', 'v', '0.4')],
             note='The asserted graph is consistent, so Pr(cons) = 1 and conditioning changes no probability.',
             checks=[('pr_cons', None, '1')]),
        inst('pr-cons-zero',
             [('Cat', 'a', '1'), ('Dog', 'a', '1'), ('Kitten', 'b', '0.5'), ('Dog', 'c', '0.6'),
              ('plays', 'a', 'chess', '0.5')],
             note='Two certain facts conflict, so Pr(cons) = 0 and the conditional probabilities are undefined.',
             checks=[('pr_cons', None, '0')]),
        inst('prop-star-representative', [f + (p,) for f, p in zip(_rep, ['0.9', '0.8', '0.7', '0.6', '0.5', '0.4', '0.3', '0.2'])],
             note='A representative instance with A = T = {0,1} and S = {0,1}^2, '
                  '8 facts. The lineage of ⊥ is the lineage of H1, and every clause contains a middle edge.',
             checks=[('lineage_uncertain', BOT,
                      [[('isTaughtBy', f'a{i}', f'x{i}'), ('isTaughtBy', f'x{i}', f'y{j}')] for i in (0, 1) for j in (0, 1)]
                      + [[('isTaughtBy', f'x{i}', f'y{j}'), ('isTaughtBy', f'y{j}', f'b{j}')] for i in (0, 1) for j in (0, 1)]),
                     ('bot_clauses_meet', None, _mid)]),
        inst('safe-groups',
             [('Cat', 'a', '0.6'), ('Dog', 'a', '0.5'), ('Kitten', 'b', '0.4'), ('Dog', 'b', '0.3'),
              ('marriedTo', 'p', 'q', '0.7'), ('siblingOf', 'p', 'q', '0.4'), ('supervisorOf', 's', 's', '0.3'),
              ('supervisorOf', 's', 't', '0.6'), ('guardianOf', 'm', 'n', '0.7'), ('guardianOf', 'n', 'm', '0.2'),
              ('Vegan', 'v', '0.6'), ('eatsMeatDish', 'v', 'd', '0.5'), ('Robot', 'r', '0.5'), ('Human', 'r', '0.6')],
             note='Each of the six safe groups has a conflict; Animal touches two safe groups.'),
        inst('mixed-groups',
             [('Cat', 'a', '0.6'), ('Dog', 'a', '0.5'), ('isTaughtBy', 'k', 'x', '0.8'), ('isTaughtBy', 'x', 'y', '0.7'),
              ('Lecturer', 'k', '0.3'), ('plays', 'a', 'chess', '0.5'), ('plays', 'z', 'go', '0.6'),
              ('Human', 'z', '0.4'), ('Robot', 'z', '0.3')],
             note='A safe group and the unsafe group have conflicts at the same time. Hobbyist touches no group, '
                  'so conditioning does not change its probability.'),
    ],
    random_specs=[rnd(3, {'V': ['a', 'b', 'c'], 'G': ['g1'], 'D': ['d1']},
                      [('Cat', 'V'), ('Dog', 'V'), ('Kitten', 'V'), ('Human', 'V'), ('Robot', 'V'),
                       ('isTaughtBy', 'V', 'V'), ('Lecturer', 'V'), ('plays', 'V', 'G'), ('marriedTo', 'V', 'V'),
                       ('siblingOf', 'V', 'V'), ('guardianOf', 'V', 'V'), ('supervisorOf', 'V', 'V'),
                       ('Vegan', 'V'), ('eatsMeatDish', 'V', 'D')], (12, 14))])

# ---------------- mixed: all four plans in one TBox
family(
    'mixed', 'All four plans in one TBox: closure, safe, guarded and lineage, with one safe and one unsafe group',
    axioms=[('trans', 'partOf'), ('subprop', 'locatedIn', 'partOf'),
            ('chain', ['worksAt', 'locatedIn'], 'worksIn'), ('sub', ('some', 'worksIn', 'Thing'), 'Employed'),
            ('disj', 'Employed', 'Retired'),
            ('sub', ('some', 'partOf', 'Region'), 'InRegion'),
            ('sub', ('some', 'worksAt', ('some', 'fundedBy', 'Agency')), 'PubliclyFunded'),
            ('sub', ('some', 'isHeadOf', 'Unit'), 'Head'), ('dom', 'hasSubunit', 'Unit'), ('rng', 'hasSubunit', 'Unit'),
            ('disj', 'Agency', 'Company')],
    plans={'partOf': 'closure', 'InRegion': 'lineage', 'PubliclyFunded': 'lineage', 'Head': 'guarded'},
    groups=[dict(relations={'Employed', 'Retired', 'worksIn', 'worksAt', 'locatedIn'}, safe=False),
            dict(relations={'Agency', 'Company'}, safe=True)],
    guards=[dict(relation='Head', link='isHeadOf', inv='hasSubunit')],
    instances=[
        inst('end-to-end',
             [('worksAt', 'alice', 'lab', '0.9'), ('locatedIn', 'lab', 'city', '0.8'),
              ('locatedIn', 'city', 'country', '0.7'), ('partOf', 'lab', 'campus', '0.6'), ('Region', 'country', '0.5'),
              ('Retired', 'alice', '0.3'), ('fundedBy', 'lab', 'fund', '0.8'), ('Agency', 'fund', '0.7'),
              ('Company', 'fund', '0.2'), ('isHeadOf', 'bob', 'lab', '0.6'), ('isHeadOf', 'bob', 'dept', '0.5'),
              ('hasSubunit', 'lab', 'dept', '0.4'), ('worksAt', 'bob', 'dept', '0.7'), ('locatedIn', 'dept', 'city', '0.6')],
             note='All four plans occur in one materialization: partOf takes the closure plan, InRegion depends on '
                  'the closure, PubliclyFunded is nested, and the guard of Head fails for bob. Employed touches '
                  'the unsafe group, and PubliclyFunded also touches the safe group.'),
    ],
    random_specs=[rnd(2, {'P': ['p1', 'p2'], 'O': ['o1', 'o2'], 'C': ['c1', 'c2'], 'A': ['f1']},
                      [('worksAt', 'P', 'O'), ('locatedIn', 'O', 'C'), ('locatedIn', 'C', 'C'), ('partOf', 'O', 'C'),
                       ('Region', 'C'), ('Retired', 'P'), ('fundedBy', 'O', 'A'), ('Agency', 'A'), ('Company', 'A'),
                       ('isHeadOf', 'P', 'O'), ('hasSubunit', 'O', 'O')], (12, 14))])

family(
    'unsatisfiable', 'An unsatisfiable class: its facts and the proofs through it vanish under conditioning, also for '
                     'relations whose other proofs touch an empty conflict group',
    axioms=[('sub', 'Library', 'Building'), ('sub', 'Library', 'Organisation'), ('disj', 'Building', 'Organisation'),
            ('dom', 'isil', 'Library'), ('sub', 'Museum', 'Building'),
            ('sub', 'Library', 'Venue'), ('sub', 'Stadium', 'Venue'), ('disj', 'Stadium', 'Closed')],
    groups=[dict(relations={'Library'}, safe=True), dict(relations={'isil'}, safe=True),
            dict(relations={'Building', 'Museum', 'Organisation'}, safe=True),
            dict(relations={'Stadium', 'Closed'}, safe=True)],
    instances=[
        inst('library',
             [('Library', 'l1', '0.5'), ('Museum', 'l1', '0.4'), ('Stadium', 'l1', '0.2'), ('isil', 'l2', 'x2', '0.3'),
              ('Organisation', 'o1', '0.6'), ('Museum', 'o1', '0.25')],
             note='Library and isil are unsatisfiable: every CQ of their rewritings entails bottom, so Pr(. | cons) '
                  'is 0. Building and Venue have the CQ Library(a) next to others; Venue touches the Stadium/Closed '
                  'group, which has no matches, yet conditioning drops the proof through Library: Pr(Venue(l1)) = 3/5, '
                  'Pr(Venue(l1) | cons) = 1/5. Bottom also has the CQ Museum(o1) & Organisation(o1).',
             checks=[('pr_cons', None, '119/400'), ('pr', ('Library', 'l1'), '1/2'), ('pr_cond', ('Library', 'l1'), '0'),
                     ('pr_cond', ('isil', 'l2', 'x2'), '0'), ('pr', ('Building', 'l1'), '7/10'),
                     ('pr_cond', ('Building', 'l1'), '2/5'), ('pr', ('Venue', 'l1'), '3/5'),
                     ('pr_cond', ('Venue', 'l1'), '1/5'), ('pr_cond', ('Organisation', 'o1'), '9/17')]),
    ])

# ---------------- reach: class memberships through one type edge and a transitive subclass relation
family(
    'reach', 'Class memberships reached by one stated type edge and then a transitive subclass relation, as in '
             'Wikidata: stated ⊑ memberOf and stated ∘ up ⊑ memberOf with up transitive (the reach route); punnedType '
             'is both a type edge and a subclass edge, so its facts make the two kinds of events dependent',
    axioms=[('subprop', 'statedNone', 'stated'), ('subprop', 'statedSource', 'stated'),
            ('subprop', 'stated', 'memberOf'), ('subprop', 'subclassOf', 'up'), ('trans', 'up'),
            ('chain', ['stated', 'up'], 'memberOf'),
            ('subprop', 'punnedType', 'stated'), ('subprop', 'punnedType', 'up')],
    plans={'up': 'closure', 'memberOf': 'lineage'},
    instances=[
        inst('single-type',
             [('statedNone', 'e', 'a', '0.9'), ('subclassOf', 'a', 'b', '0.8'), ('subclassOf', 'b', 'c', '0.7'),
              ('subclassOf', 'a', 'c', '0.5')],
             note='One type edge: Pr(memberOf(e,c)) is Pr(stated(e,a)) times the reliability of the class pair (a,c).',
             checks=[('pr', ('memberOf', 'e', 'c'), '351/500'), ('pr', ('memberOf', 'e', 'b'), '18/25')]),
        inst('two-types',
             [('statedNone', 'e', 'a', '0.5'), ('statedSource', 'e', 'b', '0.6'), ('subclassOf', 'a', 'c', '0.7'),
              ('subclassOf', 'b', 'c', '0.8'), ('subclassOf', 'c', 'd', '0.9')],
             note='Two type edges whose classes meet at c: the reach graph has the cut vertex c.',
             checks=[('pr', ('memberOf', 'e', 'd'), '2979/5000')]),
        inst('bridge',
             [('statedNone', 'e', 'a', '0.9'), ('statedNone', 'e', 'b', '0.8'), ('subclassOf', 'a', 'b', '0.5'),
              ('subclassOf', 'a', 't', '0.7'), ('subclassOf', 'b', 't', '0.6')],
             note='With the new source, the type edges and the subclass edges form a directed Wheatstone bridge, '
                  'which stays in the core.',
             checks=[('read_once', ('memberOf', 'e', 't'), False)]),
        inst('two-kinds-same-class',
             [('statedNone', 'e', 'a', '0.5'), ('statedSource', 'e', 'a', '0.4'), ('subclassOf', 'a', 'b', '0.5'),
              ('statedNone', 'e', 'b', '0.3')],
             note='Two statements give the same type edge (e,a), whose probability is that of their union.',
             checks=[('pr', ('memberOf', 'e', 'b'), '109/200')]),
        inst('entity-is-class',
             [('statedNone', 'e', 'a', '0.7'), ('subclassOf', 'a', 'z', '0.6'), ('subclassOf', 'e', 'z', '0.5'),
              ('subclassOf', 'z', 'e', '0.4')],
             note='e is also a class: its own subclass edges do not make it a member, since memberOf starts with a '
                  'type edge.',
             checks=[('pr', ('memberOf', 'e', 'z'), '21/50'), ('pr', ('memberOf', 'e', 'e'), '21/125')]),
        inst('self-stated',
             [('statedNone', 'e', 'a', '0.7'), ('subclassOf', 'a', 'z', '0.6'), ('subclassOf', 'e', 'z', '0.5'),
              ('subclassOf', 'z', 'e', '0.4'), ('statedSource', 'e', 'e', '0.2')],
             note='As entity-is-class with the type edge (e,e), through which the subclass edges of e count.',
             checks=[('pr', ('memberOf', 'e', 'z'), '239/500'), ('pr', ('memberOf', 'e', 'e'), '209/625')]),
        inst('cycle',
             [('subclassOf', 'a', 'b', '0.9'), ('subclassOf', 'b', 'c', '0.8'), ('subclassOf', 'c', 'a', '0.7'),
              ('subclassOf', 'c', 'd', '0.6'), ('statedNone', 'e', 'b', '0.5'), ('statedSource', 'e', 'c', '0.4'),
              ('statedNone', 'f', 'a', '0.3')],
             note='A subclass cycle with two type edges of e on it and one of f.'),
        inst('asserted-member',
             [('memberOf', 'e', 'c', '0.3'), ('statedNone', 'e', 'a', '0.8'), ('subclassOf', 'a', 'c', '0.5'),
              ('subclassOf', 'a', 'b', '0.6'), ('memberOf', 'e', 'b', '1')],
             note='An asserted membership is one more alternative; a certain one has probability 1.',
             checks=[('pr', ('memberOf', 'e', 'c'), '29/50'), ('pr', ('memberOf', 'e', 'b'), '1')]),
        inst('certain-hierarchy',
             [('subclassOf', 'a', 'c', '1'), ('subclassOf', 'b', 'c', '1'), ('subclassOf', 'c', 'd', '1'),
              ('statedNone', 'e', 'a', '0.6'), ('statedSource', 'e', 'b', '0.5'), ('subclassOf', 'd', 'g', '0.5')],
             note='Certain subclass edges: memberOf(e,d) holds when one of the type edges does.',
             checks=[('pr', ('memberOf', 'e', 'd'), '4/5'), ('pr', ('memberOf', 'e', 'g'), '2/5')]),
        inst('punned',
             [('punnedType', 'e', 'a', '0.6'), ('subclassOf', 'a', 'b', '0.5'), ('statedNone', 'e', 'b', '0.4'),
              ('statedNone', 'f', 'a', '0.7')],
             note='punnedType(e,a) is both the type edge (e,a) and the subclass edge (e,a), so the events of e are '
                  'dependent and its memberships take their lineage; those of f take the reach route.',
             checks=[('pr', ('memberOf', 'e', 'b'), '29/50'), ('pr', ('memberOf', 'f', 'b'), '7/20')]),
    ],
    random_specs=[rnd(4, {'E': ['e1', 'e2'], 'C': ['a', 'b', 'c', 'd']},
                      [('statedNone', 'E', 'C'), ('statedSource', 'E', 'C'), ('subclassOf', 'C', 'C'),
                       ('memberOf', 'E', 'C')], (10, 12), n_certain=(0, 2)),
                  rnd(2, {'V': ['a', 'b', 'c', 'd', 'e']},
                      [('statedNone', 'V', 'V'), ('subclassOf', 'V', 'V'), ('punnedType', 'V', 'V')], (10, 12),
                      prefix='random-punned')])
