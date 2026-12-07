import itertools
import unittest
from fractions import Fraction

from stopped_assignment import evaluate


class StoppedAssignmentTests(unittest.TestCase):
    def test_all_two_by_two_audits_against_ticket_permutations(self):
        left = ['a', 'a', 'b', None]
        right = ['x', 'y', 'y', None]
        edges = list(itertools.product('ab', 'xy'))
        for flags in itertools.product([False, True], repeat=4):
            audit = [e for e, keep in zip(edges, flags) if keep]
            value = evaluate({'a': '1/2', 'b': '1/4'}, {'x': '1/4', 'y': '1/2'}, audit)
            best = max(sum(edge in audit for edge in zip(left, perm))
                       for perm in itertools.permutations(right))
            self.assertEqual(Fraction(value['matched_mass']), Fraction(best, 4))
            self.assertEqual(Fraction(value['stopped_advantage_upper']), 1-Fraction(best, 4))
            self.assertTrue(all((a, b) in audit for a, b, _ in value['assignment']))

    def test_unknown_remainder_cannot_earn_credit(self):
        self.assertEqual(evaluate({}, {}, [])['stopped_advantage_upper'], '1')
        self.assertEqual(evaluate({'a': '1/5'}, {'b': 1}, [['a', 'b']]*2)['matched_mass'], '1/5')
        with self.assertRaises(ValueError):
            evaluate({'a': 1, 'b': '1/5'}, {}, [])
        with self.assertRaises(ValueError):
            evaluate({}, {}, [['a', 'b']])

    def test_group_credit_uses_only_audited_conditional_atoms(self):
        left = {'cut': {'mass_floor': '4/5', 'conditional_floors': {'early': '3/4', 'late': '1/4'}}}
        right = {'cut': {'mass_floor': '9/10', 'conditional_floors': {'early': '2/3'}}}
        audit = [[['cut', 'early'], ['cut', 'early']]]
        value = evaluate(left, right, audit)
        self.assertEqual(value['matched_mass'], '3/5')
        self.assertEqual(value['stopped_advantage_upper'], '2/5')
        self.assertEqual(evaluate(left, right, [])['matched_mass'], '0')
        with self.assertRaises(ValueError):
            evaluate(left, right, [['cut', 'cut']])

    def test_unused_group_capacity_and_repeated_trial_names(self):
        group = {'mass_floor': '1/2', 'conditional_floors': {'x': '1/3'}}
        left = {'a': group, 'b': group}
        matched = evaluate(left, {'target': 1}, [[['a', 'x'], 'target'], [['b', 'x'], 'target']])
        self.assertEqual(matched['matched_mass'], '1/3')
        with self.assertRaises(ValueError):
            evaluate({**left, 'other': '1/10'}, {}, [])
        with self.assertRaises(ValueError):
            evaluate({'a': {'mass_floor': '1/4', 'conditional_floors': {'x': 1, 'y': 1}}}, {}, [])

    def test_marginal_floor_is_sharp_over_finite_event_pairs(self):
        for n in range(1, 5):
            subsets = [set(i for i, bit in enumerate(mask) if bit)
                       for mask in itertools.product((False, True), repeat=n)]
            for g, e in itertools.product(range(n+1), repeat=2):
                observed = min(len(a & b) for a in subsets for b in subsets if len(a)==g and len(b)==e)
                left = {'g': {'mass_floor': str(Fraction(g, n)),
                              'marginal_floors': {'e': str(Fraction(e, n))}}}
                value = evaluate(left, {'target': 1}, [[['g', 'e'], 'target']])
                self.assertEqual(Fraction(value['matched_mass']), Fraction(observed, n))

    def test_overlapping_marginal_events_and_combined_evidence(self):
        group = {'mass_floor': '1/2', 'marginal_floors': {'a': '3/4', 'b': '3/4'}}
        edges = [[['g', key], 'target'] for key in ('a', 'b')]
        self.assertEqual(evaluate({'g': group}, {'target': 1}, edges)['matched_mass'], '1/2')
        group['conditional_floors'] = {'a': '3/4'}
        with self.assertRaises(ValueError):
            evaluate({'g': group}, {'target': 1}, edges)
        group['marginal_floors']['b'] = '1/2'
        self.assertEqual(evaluate({'g': group}, {'target': 1}, edges)['matched_mass'], '3/8')
