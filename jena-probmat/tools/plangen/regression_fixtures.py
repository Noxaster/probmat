"""Generate the planner fixtures used by TestPlanRegressions."""
import argparse
import json
from pathlib import Path

import rdflib

import plangen as G

FIXED = '#' + G.EX + 'fixed'
CASES = {
    'constant-head': [([('A', ['x'])], ('R', ['x', FIXED])),
                      ([('R', ['x', 'y'])], ('B', ['x'])),
                      ([('U', ['x'])], ('V', ['x']))],
    'constant-body': [([('R', ['x', FIXED])], ('A', ['x'])),
                      ([('A', ['x'])], ('B', ['x']))],
    'constant-bottom': [([('R', ['x', FIXED])], ('Bot', [])),
                        ([('R', ['x', 'y'])], ('A', ['x']))],
    'constant-chain-bottom': [([('A', ['x'])], ('R', ['x', FIXED])),
                              ([('R', ['x', 'y'])], ('B', ['x'])),
                              ([('B', ['x']), ('D', ['x'])], ('Bot', []))],
    'constant-closure': [([('A', ['x'])], ('R', ['x', FIXED])),
                         ([('R', ['x', 'y']), ('R', ['y', 'z'])], ('R', ['x', 'z']))],
    'projection': [([('R', ['x', 'y']), ('S', ['x', 'z'])], ('Q', ['x', 'z']))],
}

OWL_CASES = {
    'owl-nothing': ':A rdfs:subClassOf owl:Nothing .',
    'owl-nothing-range': ':R rdfs:range owl:Nothing .',
    'owl-disjoint-expression': '[] a owl:AllDisjointClasses ; owl:members (:C [ owl:intersectionOf (:A :B) ]) .',
    'owl-chain10': ':Q owl:propertyChainAxiom (' + ' '.join(f':p{i}' for i in range(10)) + ') .',
}
OWL_PREFIXES = '''@prefix : <http://ex.org/o#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
'''


def write_case(root, name, *, defer_tbox_plans=False):
    family = Path(root) / name
    family.mkdir(parents=True, exist_ok=True)
    if name in OWL_CASES:
        ttl = OWL_PREFIXES + OWL_CASES[name]
        (family / 'tbox.ttl').write_text(ttl)
        onto = G.T.translate_graph(rdflib.Graph().parse(data=ttl, format='turtle'), name)
        rules = [([(r.removeprefix(G.EX), a) for r, a in b], (h[0].removeprefix(G.EX), h[1]))
                 for b, h in onto.rules]
    else:
        rules = CASES[name]
    (family / 'rules.json').write_text(json.dumps([dict(body=b, head=h) for b, h in rules], indent=2))

    def atom(a):
        relation, args = a
        if relation == 'Bot':
            return f'(<{G.EX}_bot> <{G.EX}_bot> <{G.EX}_bot>)'
        terms = ['<' + t[1:] + '>' if t.startswith('#') else '?' + t for t in args]
        if len(terms) == 1:
            return f'({terms[0]} <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <{G.EX}{relation}>)'
        return f'({terms[0]} <{G.EX}{relation}> {terms[1]})'

    (family / 'rules.jena').write_text(''.join(
        f'[r{i}: {" ".join(atom(a) for a in b)} -> {atom(h)}]\n' for i, (b, h) in enumerate(rules)))
    if name == 'constant-head':
        (family / 'tbox.ttl').write_text('''@prefix : <http://ex.org/o#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
:A rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :R ; owl:hasValue :fixed ] .
:R rdfs:domain :B .
:U rdfs:subClassOf :V .
''')
    if (family / 'tbox.ttl').exists():
        if defer_tbox_plans:
            return None
        plans = G.build_family(str(family), str(family / 'plans'), False)
        for filename in ('rules.json', 'rules.jena'):
            (family / filename).write_text((family / 'plans' / filename).read_text())
        return plans
    rules = G.load_rules(family / 'rules.json')
    return G._build_rules(rules, G.onto_from_rules(rules, name), name,
                          str(family), str(family / 'plans'), False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output')
    parser.add_argument('--defer-tbox-plans', action='store_true',
                        help='leave TBox plan generation to the Java fixture installer')
    args = parser.parse_args()
    for case in list(CASES) + list(OWL_CASES):
        write_case(args.output, case, defer_tbox_plans=args.defer_tbox_plans)
