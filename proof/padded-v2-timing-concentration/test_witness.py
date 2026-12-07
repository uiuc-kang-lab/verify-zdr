"""Check exact timing concentration on finite first-positive populations."""
from fractions import Fraction
from itertools import combinations_with_replacement
import unittest

from witness import archived_thresholds, bound


class TimingConcentration(unittest.TestCase):
    def test_exact_fraction_and_zero_floor(self):
        fast, late, outside = Fraction(1, 3), Fraction(2, 5), Fraction(1, 12)
        result = bound(fast, late, outside)
        self.assertIs(type(result), Fraction)
        self.assertEqual(result, Fraction(1, 4))
        self.assertEqual(bound(late, fast, outside), result)
        self.assertEqual(bound(fast, late, fast), 0)
        self.assertEqual(bound(fast, late, Fraction(9, 10)), 0)
        self.assertEqual(bound(Fraction(0), Fraction(1), Fraction(0)), 0)

    def test_impossible_mass_inputs_are_rejected(self):
        half = Fraction(1, 2)
        for invalid in (Fraction(-1, 7), Fraction(8, 7), True, 0.5):
            for index in range(3):
                values = [half, half, half]
                values[index] = invalid
                with self.subTest(values=values), self.assertRaises(ValueError):
                    bound(*values)
        with self.assertRaises(ValueError):
            bound(Fraction(2, 3), half, Fraction(0))

    def test_archived_strict_split_uses_inclusive_deadlines(self):
        expected = {
            "early_deadline_ns": 1_849_044_255,
            "late_deadline_ns": 1_863_017_698,
            "max_band_width_ns": 13_973_443,
            "runs": [1_849_044_255, 1_863_017_699],
        }
        archived = archived_thresholds()
        self.assertEqual({key: archived[key] for key in expected}, expected)

    def test_exhaustive_small_populations_attain_each_bound(self):
        size = 4
        early, late = 1, 2
        times = (0, early, late, late + 1, None)
        bands = [(lo, hi) for lo in range(late + 2) for hi in range(lo, late + 2)
                 if hi - lo <= late - early]

        def votes(population, deadline):
            return sum(t is not None and t <= deadline for t in population)

        populations = list(combinations_with_replacement(times, size))
        ideal = {
            (votes(p, early), votes(p, late), sum(t is None or t < lo or t > hi for t in p))
            for p in populations for lo, hi in bands
        }
        observed = {}
        for population in populations:
            first, second = votes(population, early), votes(population, late)
            fast, slow = first, size - second
            for ideal_first, ideal_second, outside in ideal:
                discrepancy = max(abs(first - ideal_first), abs(second - ideal_second))
                for limit in range(outside, size + 1):
                    key = (fast, slow, limit)
                    observed[key] = min(observed.get(key, size), discrepancy)

        expected = {(fast, slow, outside)
                    for fast in range(size + 1) for slow in range(size - fast + 1)
                    for outside in range(size + 1)}
        self.assertEqual(set(observed), expected)
        for counts, minimum_gap in observed.items():
            with self.subTest(counts=counts):
                self.assertEqual(Fraction(minimum_gap, size), bound(*(Fraction(n, size) for n in counts)))

    def test_widening_band_to_include_both_closed_endpoints_can_erase_gap(self):
        early, late = 1, 2
        population = (early, late + 1)
        lo, hi = population
        self.assertEqual(hi - lo, late - early + 1)
        self.assertTrue(all(lo <= t <= hi for t in population))
        self.assertEqual(bound(Fraction(1, 2), Fraction(1, 2), Fraction(0)), Fraction(1, 2))
        # If the ideal uses this same population, both deadline gaps are zero.
        for deadline in (early, late):
            real_votes = sum(t <= deadline for t in population)
            ideal_votes = sum(lo <= t <= min(hi, deadline) for t in population)
            self.assertEqual(real_votes, ideal_votes)


if __name__ == "__main__":
    unittest.main()
