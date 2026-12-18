"""Regression tests for OWL rule translation and unsupported datatype restrictions."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

import rdflib

import probmat_tbox_lib as T

EX = 'http://ex.org/o#'
PREFIX = '''@prefix : <http://ex.org/o#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
'''


def translate(ttl, **kwargs):
    return T.translate_graph(rdflib.Graph().parse(data=PREFIX + ttl, format='turtle'), 'test', **kwargs)


def normalized(onto):
    return {T.Onto.rule_key([(r.removeprefix(EX), a) for r, a in b], (h[0].removeprefix(EX), h[1]))
            for b, h in onto.rules}


def rule(body, head=('Bot', ())):
    return T.Onto.rule_key(body, head)


class TestNothing(unittest.TestCase):
    def test_nothing_on_the_right_is_bottom(self):
        for predicate in ['rdfs:subClassOf', 'owl:equivalentClass']:
            with self.subTest(predicate=predicate):
                onto = translate(f':A {predicate} owl:Nothing .')
                self.assertEqual(normalized(onto), {rule([('A', ('x',))])})

    def test_nothing_on_the_left_has_no_matches(self):
        onto = translate('owl:Nothing rdfs:subClassOf :A .')
        self.assertEqual(onto.rules, [])
        onto = translate('[ owl:intersectionOf ( :A owl:Nothing ) ] rdfs:subClassOf :B .')
        self.assertEqual(onto.rules, [])

    def test_nested_nothing_keeps_the_required_body(self):
        onto = translate(':A rdfs:subClassOf [ owl:intersectionOf ( :B owl:Nothing ) ] .')
        self.assertEqual(normalized(onto), {rule([('A', ('x',))]), rule([('A', ('x',))], ('B', ('x',)))})
        onto = translate('''[ a owl:Restriction ; owl:onProperty :p ; owl:someValuesFrom owl:Nothing ]
                            rdfs:subClassOf :A .''')
        self.assertEqual(onto.rules, [])
        onto = translate(''':A rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ;
                            owl:allValuesFrom owl:Nothing ] .''')
        self.assertEqual(normalized(onto), {rule([('A', ('x',)), ('p', ('x', 'y'))])})

    def test_nothing_domain_and_range_reject_any_matching_edge(self):
        for predicate in ['rdfs:domain', 'rdfs:range']:
            with self.subTest(predicate=predicate):
                self.assertEqual(normalized(translate(f':p {predicate} owl:Nothing .')),
                                 {rule([('p', ('x', 'y'))])})

    def test_nothing_disjointness_and_complement_are_vacuous(self):
        for ttl in [':A owl:disjointWith owl:Nothing .',
                    ':A rdfs:subClassOf [ owl:complementOf owl:Nothing ] .']:
            self.assertEqual(translate(ttl).rules, [])


class TestDisjointClasses(unittest.TestCase):
    def test_intersection_member_is_expanded(self):
        onto = translate('[] a owl:AllDisjointClasses ; owl:members ( :C [ owl:intersectionOf (:A :B) ] ) .')
        self.assertEqual(normalized(onto), {rule([('C', ('x',)), ('A', ('x',)), ('B', ('x',))])})
        self.assertEqual(onto.axioms['translated:AllDisjointClasses'], 1)

    def test_all_pairs_and_union_branches_are_retained(self):
        onto = translate('[] a owl:AllDisjointClasses ; owl:members ( :C :D [ owl:unionOf (:A :B) ] ) .')
        self.assertEqual(normalized(onto), {rule([(a, ('x',)), (b, ('x',))])
                         for a, b in [('C', 'D'), ('C', 'A'), ('C', 'B'), ('D', 'A'), ('D', 'B')]})

    def test_anonymous_existentials_use_distinct_witnesses(self):
        onto = translate('''[] a owl:AllDisjointClasses ; owl:members (
            [ a owl:Restriction ; owl:onProperty :p ; owl:someValuesFrom :A ]
            [ a owl:Restriction ; owl:onProperty :q ; owl:someValuesFrom :B ] ) .''')
        self.assertEqual(normalized(onto), {rule([('p', ('x', 'u')), ('A', ('u',)),
                                                ('q', ('x', 'v')), ('B', ('v',))])})

    def test_unsupported_members_are_not_counted_as_fully_translated(self):
        restriction = '[ a owl:Restriction ; owl:onProperty :p ; owl:minCardinality 2 ]'
        partial = translate(f'[] a owl:AllDisjointClasses ; owl:members (:A :B {restriction}) .')
        self.assertEqual(normalized(partial), {rule([('A', ('x',)), ('B', ('x',))])})
        self.assertEqual(partial.axioms['partly-translated:AllDisjointClasses'], 1)
        unsupported = translate(f'[] a owl:AllDisjointClasses ; owl:members (:A {restriction}) .')
        self.assertEqual(unsupported.rules, [])
        self.assertEqual(unsupported.axioms['outside-RL:AllDisjointClasses'], 1)


class TestDatatypeRestrictions(unittest.TestCase):
    def test_some_and_all_values_from_are_rejected(self):
        for kind in ['someValuesFrom', 'allValuesFrom']:
            for filler in ['xsd:integer', '[ a rdfs:Datatype ; owl:onDatatype xsd:integer ]']:
                with self.subTest(kind=kind, filler=filler):
                    ttl = f':C rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:{kind} {filler} ] .'
                    with self.assertRaisesRegex(T.UnsupportedDatatypeError, 'datatype reasoning'):
                        translate(ttl)

    def test_custom_datatypes_and_declared_data_properties_are_rejected(self):
        cases = [(':D a rdfs:Datatype .', ':D'), (':p a owl:DatatypeProperty .', ':D'),
                 ('', '[ owl:intersectionOf (xsd:integer xsd:nonNegativeInteger) ]')]
        for declarations, filler in cases:
            with self.assertRaises(T.UnsupportedDatatypeError):
                translate(declarations + f' [ owl:onProperty :p ; owl:someValuesFrom {filler} ] rdfs:subClassOf :C .')
        with self.assertRaises(T.UnsupportedDatatypeError):
            translate('[ owl:onProperty :p ; owl:someValuesFrom :D ] rdfs:subClassOf :C .', literal_types=[EX + 'D'])

    def test_nested_datatype_restrictions_are_rejected(self):
        with self.assertRaises(T.UnsupportedDatatypeError):
            translate(''':C rdfs:subClassOf [ owl:intersectionOf ( :A
                [ owl:onProperty :p ; owl:allValuesFrom xsd:integer ] ) ] .''')

    def test_literal_values_and_qualified_data_ranges_are_rejected(self):
        for restriction in ['owl:hasValue "3"^^xsd:integer',
                            'owl:maxQualifiedCardinality 0 ; owl:onDataRange xsd:integer']:
            with self.assertRaises(T.UnsupportedDatatypeError):
                translate(f':C rdfs:subClassOf [ owl:onProperty :p ; {restriction} ] .')

    def test_object_restrictions_are_translated(self):
        onto = translate('[ owl:onProperty :p ; owl:someValuesFrom :A ] rdfs:subClassOf :C .')
        self.assertEqual(normalized(onto), {rule([('p', ('x', 'y')), ('A', ('y',))], ('C', ('x',)))})

    def test_planner_rejects_the_tbox_before_writing_plans(self):
        sys.path.insert(0, str(Path(__file__).resolve().parent / 'plangen'))
        import plangen as G
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'rules.json').write_text(json.dumps([dict(body=[['p', ['x', 'y']]], head=['C', ['x']])]))
            (root / 'tbox.ttl').write_text(PREFIX + '''[ owl:onProperty :p ; owl:someValuesFrom xsd:integer ]
                                                    rdfs:subClassOf :C .''')
            with self.assertRaises(T.UnsupportedDatatypeError):
                G.build_family(str(root), str(root / 'plans'), False)
            self.assertFalse((root / 'plans').exists())


class TestPropertyChains(unittest.TestCase):
    def test_chains_have_one_more_variable_than_edges(self):
        for size in [2, 9, 10, 12, 30]:
            with self.subTest(size=size):
                chain = ' '.join(f':p{i}' for i in range(size))
                onto = translate(f':Q owl:propertyChainAxiom ({chain}) .')
                expected = rule([(f'p{i}', (f'x{i}', f'x{i + 1}')) for i in range(size)], ('Q', ('x0', f'x{size}')))
                self.assertEqual(normalized(onto), {expected})


if __name__ == '__main__':
    unittest.main()
