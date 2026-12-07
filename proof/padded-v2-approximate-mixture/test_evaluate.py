from fractions import Fraction as F
from itertools import product
import json
import unittest

from evaluate import calibrate, evaluate, unique


def rows(*weights):
    return [{"joint_outcome_sha256": f"{i:064x}", "weight": n} for i, n in enumerate(weights)]


def family(public_fast, public_slow, *cases):
    return {"format": "fv-zdr/v2-finite-component-comparison/v1", "public_scope_sha256": "01" * 32,
            "public_components": {"fast": rows(*public_fast), "slow": rows(*public_slow)},
            "original_cases": [{"fast": rows(*f), "slow": rows(*s)} for f, s in cases]}


class JointComparison(unittest.TestCase):
    def test_asymmetric_calibration_with_different_original_masses(self):
        # The real fast component puts half of its weight on a third joint outcome.
        data = family((1,), (0, 1), ((1, 0, 1), (0, 6)), ((3, 0, 3), (0, 2)))
        result = evaluate(data)
        self.assertEqual(result["fast_range"], ["1/4", "3/4"])
        self.assertEqual(result["component_distance_upper"], {"fast": "1/2", "slow": "0"})
        self.assertEqual(result["public_fast_probability"], "7/12")
        self.assertEqual(result["uniform_component_ceiling"], "11/24")
        self.assertEqual(result["maximum_exact_joint_gap_for_selected_mixture"], "11/24")

    def test_joint_outcome_detects_changed_correlation(self):
        # Four digests encode (byte, next cursor) = 00, 01, 10, 11.
        # Both marginals are fair in each arm. Their joint supports are disjoint.
        data = family((1, 0, 0, 1), (0, 1), ((0, 2, 2, 0), ()))
        result = evaluate(data)
        self.assertEqual(result["component_distance_upper"]["fast"], "1")
        self.assertEqual(result["maximum_exact_joint_gap_for_selected_mixture"], "1")

    def test_zero_mass_components_and_duplicate_occurrences(self):
        data = family((1,), (0, 1), ((), (0, 3)), ((5,), ()))
        data["original_cases"][0]["slow"] += rows(0, 2)
        result = evaluate(data)
        self.assertEqual(result["component_distance_upper"], {"fast": "0", "slow": "0"})
        self.assertEqual(result["public_fast_probability"], "1/2")
        self.assertEqual(result["uniform_component_ceiling"], "1/2")
        self.assertEqual(result["maximum_exact_joint_gap_for_selected_mixture"], "1/2")

    def test_calibration_is_minimal_on_small_rational_grid(self):
        grid = [F(k, 4) for k in range(5)]
        for low, high, fast, slow in product(grid, repeat=4):
            if low > high:
                continue
            m, best = calibrate(low, high, fast, slow)
            for alternative in [*grid, m]:
                costs = [abs(x - alternative) + min(x, alternative) * fast + min(1-x, 1-alternative) * slow
                         for x in (low, high)]
                self.assertLessEqual(best, max(costs))
                if alternative == m:
                    self.assertEqual(best, max(costs))

    def test_rejects_invalid_populations(self):
        for data in (family((), (1,), ((1,), ())), family((1,), (1,)), family((1,), (1,), ((), ())),
                     family((1,), (1,), ((True,), ())), family((1,), (1,), ((-1,), ()))):
            with self.subTest(data=data), self.assertRaises(ValueError):
                evaluate(data)
        with self.assertRaises(ValueError):
            json.loads('{"weight":1,"weight":2}', object_pairs_hook=unique)


if __name__ == "__main__":
    unittest.main()
