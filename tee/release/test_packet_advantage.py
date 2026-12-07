"""Exact resource arithmetic for the pinned packet game."""
import ast
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'proof/noise-packets'))
import packet_advantage_inputs as risk


def direct(tree, counts, leaves):
    if isinstance(tree, ast.Constant):
        return tree.value
    if isinstance(tree, ast.Name):
        name, idx = tree.id.split('_')
        return (counts if name == 'count' else leaves)[int(idx)]
    a, b = direct(tree.left, counts, leaves), direct(tree.right, counts, leaves)
    if isinstance(tree.op, ast.Add):
        return a + b
    if isinstance(tree.op, ast.Mult):
        return a * b
    if isinstance(tree.op, ast.Pow):
        return a ** b
    raise AssertionError(tree.op)


class PacketRiskTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.domain, cls.calls, cls.terms = risk.scope(2, 3, 7)
        cls.template = {'domain': cls.domain, 'primitive_upper': dict.fromkeys(risk.PRIMITIVES),
                        'hashoutput_cardinality_lower': None}

    def test_pinned_outer_sum_with_independent_leaf_values(self):
        calls, tree = risk.parse_outer(risk.resources.underlying()['bit_secrecy'])
        self.assertEqual(calls, self.calls)
        self.assertEqual((len(calls), len(self.terms)), (38, 45))
        for case in range(40):
            counts = [(case * (i + 2) + i) % 7 for i in range(len(risk.COUNTS))]
            leaves = [Fraction((case + i) % 17, i + 9) for i in range(len(calls))]
            spread = 0
            for coefficient, powers, leaf in self.terms:
                for i, exponent in powers:
                    coefficient *= counts[i] ** exponent
                spread += coefficient * leaves[leaf]
            self.assertEqual(spread, direct(tree, counts, leaves))

    def test_family_envelope_floor_and_trivial_cap(self):
        assumptions = deepcopy(self.template)
        assumptions['primitive_upper'] = dict.fromkeys(risk.PRIMITIVES, '0')
        assumptions['hashoutput_cardinality_lower'] = 16
        # At cap 3 the sole remaining term is 2*3/16. W=7 gives 2 tickets.
        for values, expected in [('0', 2), ('1', 7)]:
            assumptions['primitive_upper']['P_hash'] = values
            got = risk.evaluate(assumptions, 7)
            self.assertEqual(got['game_gap_tickets_upper'], expected)
            self.assertEqual(sum(got['contributions'].values()), got['outer_numerator'])
        self.assertEqual(risk.evaluate(assumptions, 1)['game_gap_tickets_upper'], 1)

    def test_commands_clamp_counts_and_retain_signed_time_aliases(self):
        empty, _, _ = risk.scope(0, 99, 0)
        self.assertTrue(all(cap == 0 for name, cap in empty['outer_resource_caps'].items() if name.startswith('#')))
        self.assertEqual(empty['outer_resource_caps']['n_S'], 1)
        self.assertTrue(any(' - ' in value for value in self.domain['time_aliases'].values()))
        self.assertTrue(any('-inf' in call for call in self.calls))

    def test_scope_substitution_and_missing_inputs(self):
        for mutation in ('alias', 'cap', 'query', 'game', 'primitive', 'float', 'zero_cardinality'):
            d = deepcopy(self.template)
            d['primitive_upper'] = dict.fromkeys(risk.PRIMITIVES, '1/10')
            d['hashoutput_cardinality_lower'] = 31
            if mutation == 'alias':
                d['domain']['time_aliases']['time_1'] = '0'
            elif mutation == 'cap':
                d['domain']['outer_resource_caps']['#c_config_initiator'] = 0
            elif mutation == 'query':
                d['domain']['primitive_calls'][0] = d['domain']['primitive_calls'][1]
            elif mutation == 'game':
                d['domain']['game_sha256'] = '00' * 32
            elif mutation == 'primitive':
                del d['primitive_upper']['P_enc']
            elif mutation == 'float':
                d['primitive_upper']['P_enc'] = 0.0001
            else:
                d['hashoutput_cardinality_lower'] = 0
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                risk.evaluate(d, 13)

    def test_rejects_unrecognized_outer_operations(self):
        for expr in ('P_hash(time_1) - P_enc(time_2)', 'P_hash(time_1) * P_enc(time_2)',
                     'P_hash(time_1) + 7', 'leaf_0 + P_hash(time_1)', 'P_hash(time_3',
                     'unknown(P_hash(time_1))', 'n_C^3 * P_hash(time_1)'):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                risk.flatten(expr)
