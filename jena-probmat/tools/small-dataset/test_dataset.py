#!/usr/bin/env python3
"""Input validation for synthetic dataset generation."""
import os
import sys

if os.environ.get('PYTHONHASHSEED') != '0':
    os.execvpe(sys.executable, [sys.executable] + sys.argv, {**os.environ, 'PYTHONHASHSEED': '0'})

from fractions import Fraction
from pathlib import Path
import tempfile
import unittest

import build
import families


class TestProbabilityExport(unittest.TestCase):
    def test_ordinary_and_certain_probabilities_keep_their_output(self):
        self.assertEqual(build.abox_ttl([(('A', ('a',)), Fraction('0.5'))]).count('pm:prob 0.5 .'), 1)
        self.assertIn('pm:prob 1.0 .', build.abox_ttl([(('A', ('a',)), Fraction(1))]))
        self.assertIn('pm:prob 0.3333333333333333 .', build.abox_ttl([(('A', ('a',)), Fraction(1, 3))]))

    def test_probabilities_that_round_to_endpoints_are_rejected(self):
        for probability in [1 - Fraction(1, 10 ** 20), Fraction(1, 10 ** 400)]:
            with self.subTest(probability=probability), self.assertRaisesRegex(ValueError, 'rounds to'):
                build.abox_ttl([(('A', ('a',)), probability)])

    def test_out_of_range_probabilities_are_rejected(self):
        for probability in [Fraction(0), Fraction(-1, 2), Fraction(3, 2)]:
            with self.subTest(probability=probability), self.assertRaisesRegex(ValueError, 'outside'):
                build.abox_ttl([(('A', ('a',)), probability)])

    def test_invalid_probability_creates_no_instance_files(self):
        with tempfile.TemporaryDirectory() as root:
            output = Path(root) / 'instance'
            spec = families.inst('near-one', [('A', 'a', str(1 - Fraction(1, 10 ** 20)))])
            with self.assertRaisesRegex(ValueError, 'rounds to'):
                build.run_instance(dict(name='boundary'), {}, [], spec, str(output))
            self.assertFalse(output.exists())


class TestRandomInstances(unittest.TestCase):
    def generate(self, pools, schema, uncertain, certain=(0, 0), count=1):
        return build.random_instances(dict(name='counts', random=[families.rnd(
            count, pools, schema, uncertain, certain)]))

    def test_requested_counts_and_seed_are_preserved(self):
        args = ({'V': ['a', 'b', 'c']}, [('A', 'V')], (2, 2), (1, 1), 3)
        result = self.generate(*args)
        self.assertEqual(result, self.generate(*args))
        self.assertEqual(len(result), 3)
        for instance in result:
            facts = instance['facts']
            self.assertEqual(len({f[:-1] for f in facts}), 3)
            self.assertEqual(sum(Fraction(f[-1]) < 1 for f in facts), 2)
            self.assertEqual(sum(Fraction(f[-1]) == 1 for f in facts), 1)

    def test_insufficient_candidates_fail_before_sampling(self):
        for uncertain, certain in [((5, 5), (0, 0)), ((0, 2), (0, 0)), ((1, 1), (1, 1))]:
            with self.subTest(uncertain=uncertain, certain=certain), self.assertRaisesRegex(ValueError, 'unique candidates'):
                self.generate({'V': ['a']}, [('A', 'V')], uncertain, certain)

    def test_duplicate_candidates_do_not_create_duplicate_facts(self):
        args = ({'V': ['a', 'a', 'b']}, [('A', 'V'), ('A', 'V')])
        result = self.generate(*args, (2, 2))
        self.assertEqual(len({f[:-1] for f in result[0]['facts']}), 2)
        with self.assertRaisesRegex(ValueError, 'unique candidates'):
            self.generate(*args, (3, 3))

    def test_invalid_ranges_and_counts_are_rejected(self):
        for bounds in [(-1, 1), (2, 1), (0, 1.5), (0,), (0, True), None]:
            with self.subTest(bounds=bounds), self.assertRaisesRegex(ValueError, 'range'):
                self.generate({'V': ['a']}, [('A', 'V')], bounds)
        for count in [-1, 0.5, True]:
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, 'count'):
                self.generate({'V': ['a']}, [('A', 'V')], (0, 1), count=count)

    def test_empty_instances_are_allowed(self):
        self.assertEqual(self.generate({'V': []}, [('A', 'V')], (0, 0))[0]['facts'], [])


if __name__ == '__main__':
    unittest.main()
