import unittest
from fractions import Fraction
from itertools import product

from prefix_distance import interval_advantage


def rows(left, right):
    return [dict(rounds=[dict(signal=[], public=tick, private=[])], left=l, right=r)
            for tick, (l, r) in enumerate(zip(left, right))]


class IntervalAdvantageTest(unittest.TestCase):
    def test_normalization_only(self):
        bounds = [[0, "2/5"]] * 3
        result = interval_advantage(rows(bounds, bounds))
        self.assertEqual(result["advantage_upper"], "1/5")
        for witness in ("attaining_left", "attaining_right"):
            masses = list(map(Fraction, result[witness]))
            self.assertEqual(sum(masses), 1)
            self.assertTrue(all(0 <= p <= Fraction(2, 5) for p in masses))

    def test_asymmetric_boxes_against_enumerated_laws(self):
        left = [[0, 2], [1, 3], [1, 2]]
        right = [[1, 3], [0, 2], [1, 3]]

        def laws(box):
            return [law for law in product(*(range(lo, hi + 1) for lo, hi in box)) if sum(law) == 4]

        def probabilities(box):
            return [[str(Fraction(value, 4)) for value in bounds] for bounds in box]

        expected = max(1 - sum(Fraction(min(a, b), 4) for a, b in zip(p, q))
                       for p, q in product(laws(left), laws(right)))
        result = interval_advantage(rows(probabilities(left), probabilities(right)))
        self.assertEqual(Fraction(result["advantage_upper"]), expected)

    def test_unlisted_histories_can_be_disjoint(self):
        histories = rows([["49/50", 1]], [["49/50", 1]])
        self.assertEqual(interval_advantage(histories)["advantage_upper"], "0")
        result = interval_advantage({"histories": histories})
        self.assertEqual(result["advantage_upper"], "1/50")
        witness = result["unlisted_witness"]
        self.assertEqual(Fraction(result["attaining_left"][0]) + Fraction(witness["left_mass"]), 1)
        self.assertEqual(Fraction(result["attaining_right"][0]) + Fraction(witness["right_mass"]), 1)
        accepted = result["accepting_row_indices"]
        gap = sum(Fraction(result["attaining_left"][i]) - Fraction(result["attaining_right"][i]) for i in accepted)
        self.assertEqual(gap + Fraction(witness["left_mass"]), Fraction(1, 50))

    def test_aggregate_tail_bounds_and_empty_support(self):
        data = {"histories": rows([[0, 1]], [[0, 1]]),
                "unlisted": {"left": [0, "1/20"], "right": [0, "1/10"]}}
        self.assertEqual(interval_advantage(data)["advantage_upper"], "1/10")
        self.assertEqual(interval_advantage({"histories": []})["advantage_upper"], "1")
        with self.assertRaises(ValueError):
            interval_advantage(dict(data, histories=[]))

    def test_singleton_and_invalid_support(self):
        self.assertEqual(interval_advantage(rows([[0, 1]], [[0, 1]]))["advantage_upper"], "0")
        row = rows([[0, 1]], [[0, 1]])[0]
        with self.assertRaises(ValueError):
            interval_advantage([row, row])
        with self.assertRaises(ValueError):
            interval_advantage(rows([[0, "3/4"]], [[0, 1]]))
        with self.assertRaises(ValueError):
            interval_advantage(rows([["3/4", 1]] * 2, [[0, 1]] * 2))


if __name__ == "__main__":
    unittest.main()
