import unittest
from fractions import Fraction
from math import comb

from prefix_distance import paired_advantage, paired_upper


class PairedAdvantageTest(unittest.TestCase):
    def test_exact_outward_rounding(self):
        alpha = Fraction(1, 20)
        for n in (1, 7, 100):
            for k in range(n):
                def cdf(p):
                    return sum(comb(n, j) * p**j * (1-p)**(n-j) for j in range(k+1))
                upper = paired_upper(n, k, alpha)
                self.assertLessEqual(cdf(upper), alpha)
                self.assertGreater(cdf(upper-Fraction(1, 2**32)), alpha)
            self.assertEqual(paired_upper(n, n, alpha), 1)

    def test_full_history_and_inconclusive(self):
        def history(clock):
            return [dict(signal=[], public=clock, private=[True])]
        pairs = [dict(left=[], right=[]), dict(left=None, right=None),
                 dict(left=history(1), right=history(2)), dict(left=[], right=history(1))]
        result = paired_advantage(dict(planned_pairs=4, alpha="1/20", pairs=pairs))
        self.assertEqual((result["unequal_or_inconclusive"], result["inconclusive_pairs"]), (3, 1))

    def test_incomplete_data(self):
        for pairs in ([], [dict(left=None, right={})]):
            with self.assertRaises(ValueError):
                paired_advantage(dict(planned_pairs=1, alpha="1/20", pairs=pairs))

    def test_audit_error_charged_once(self):
        data = dict(planned_pairs=100, alpha="1/20", pairs=[dict(left=[], right=[])]*100)
        base = paired_advantage(data)
        adjusted = paired_advantage(dict(data, audit_error_upper="1/100"))
        self.assertEqual(adjusted["binomial_upper"], base["advantage_confidence_upper"])
        self.assertEqual(Fraction(adjusted["advantage_confidence_upper"]),
                         Fraction(base["advantage_confidence_upper"])+Fraction(1, 100))
        self.assertEqual(paired_advantage(dict(data, audit_error_upper="1"))["advantage_confidence_upper"], "1")
        for invalid in ("-1/100", "101/100", True):
            with self.assertRaises(ValueError):
                paired_advantage(dict(data, audit_error_upper=invalid))
