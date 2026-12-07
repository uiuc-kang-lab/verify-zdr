import copy
import unittest
from collections import defaultdict
from fractions import Fraction

from prefix_distance import history_key, timing_bands


def row(start, end, offsets, mass):
    return dict(first_tick=[start, end], offsets=offsets, mass=mass,
                rounds=[dict(signal=[], public="forward", private=[]) for _ in offsets])


def expanded(rows):
    result = defaultdict(Fraction)
    for r in rows:
        start, end = r["first_tick"]
        for anchor in range(start, end):
            rounds = copy.deepcopy(r["rounds"])
            for event, offset in zip(rounds, r["offsets"]):
                event["public"] = dict(observation=event["public"], tick=None if offset is None else anchor+offset)
            result[history_key(rounds)] += Fraction(r["mass"]) / (end-start)
    return result


class TimingBandTest(unittest.TestCase):
    def test_sweep_matches_enumeration(self):
        left = [row(1, 4, [0, 7], "1/4"), row(2, 5, [0, 7], "1/4"), row(0, 1, [], "1/2")]
        right = [row(2, 5, [0, 7], "1/4"), row(1, 4, [0, 8], "1/4"), row(0, 1, [], "1/2")]
        p, q = expanded(left), expanded(right)
        exact = 1-sum(min(v, q[h]) for h, v in p.items())
        self.assertEqual(Fraction(timing_bands(dict(left=left, right=right))["exact_advantage"]), exact)

    def test_joint_correlation(self):
        # Same first readings, second readings, and inter-read spacings in aggregate.
        def from_clocks(clocks):
            return [row(a, a+1, [0, b-a], "1/3") for a, b in clocks]
        left = from_clocks([(0, 4), (1, 3), (2, 5)])
        right = from_clocks([(0, 3), (1, 5), (2, 4)])
        self.assertEqual(timing_bands(dict(left=left, right=right))["exact_advantage"], "1")

    def test_large_partial_support(self):
        width = 10**12
        left = [row(0, width, [None, 0, 8], "9/10")]
        right = [row(0, width, [None, 0, 8], "4/5")]
        result = timing_bands(dict(left=left, right=right, partial=True))
        self.assertEqual((result["advantage_upper"], result["bands"]), ("1/5", 1))
        self.assertNotIn("exact_advantage", result)
        with self.assertRaises(ValueError):
            timing_bands(dict(left=left, right=right))

    def test_metadata_and_absence(self):
        left = [row(1, 3, [0, None], 1)]
        for field in ("private", "public", "signal"):
            right = copy.deepcopy(left)
            right[0]["rounds"][0][field] = "different"
            self.assertEqual(timing_bands(dict(left=left, right=right))["exact_advantage"], "1")
        for bad in (row(1, 3, [1], 1), row(1, 3, [None], 1), row(1, 3, [0, -2], 1)):
            with self.assertRaises(ValueError):
                timing_bands(dict(left=left, right=[bad]))


class TimingCapacityTest(unittest.TestCase):
    def test_worst_case_by_enumeration(self):
        from itertools import product
        from prefix_distance import capacity_credit

        for width in (1, 2, 3):
            for u, v in ((1, 2), (3, 2), (0, 3)):
                left = list(product(range(u+1), repeat=width))
                right = list(product(range(v+1), repeat=width))
                minima = {}
                for p, q in product(left, right):
                    masses = (sum(p), sum(q))
                    overlap = sum(map(min, p, q))
                    minima[masses] = min(minima.get(masses, overlap), overlap)
                for (lp, rq), expected in minima.items():
                    got, _ = capacity_credit(width, (Fraction(lp, 9), Fraction(u, 9)),
                                             (Fraction(rq, 9), Fraction(v, 9)))
                    self.assertEqual(got, Fraction(expected, 9))

    def test_partial_and_large(self):
        from prefix_distance import timing_capacities

        width = 10**12
        r = row(0, width, [0, 7], 1)
        del r["mass"]
        r["left"] = r["right"] = dict(mass_floor="49/50", tick_cap=str(Fraction(21, 20*width)))
        self.assertEqual(timing_capacities([r])["advantage_upper"], "9/100")
        self.assertEqual(timing_capacities([])["advantage_upper"], "1")
        r["left"] = r["right"] = dict(mass_floor="1/10", tick_cap="1")
        with self.assertRaisesRegex(ValueError, "disjoint"):
            timing_capacities([r, r])
        r["left"] = dict(mass_floor="1", tick_cap="0")
        with self.assertRaises(ValueError):
            timing_capacities([r])
