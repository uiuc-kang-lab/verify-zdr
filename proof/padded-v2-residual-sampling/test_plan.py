"""Check residual planning against a small exhaustive finite-population oracle."""

from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path
import runpy
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch


SCRIPT = Path(__file__).with_name("plan.py")
PLANNER = runpy.run_path(str(SCRIPT))
PLAN = PLANNER["plan"]


def exact_oracle(population, good, bad, budget, risk):
    unresolved = population - good - bad
    if Fraction(bad, population) > budget:
        return "budget_violated", None, None
    if Fraction(bad + unresolved, population) <= budget:
        return "budget_proven", None, None
    over_budget = next(count for count in range(unresolved + 1)
                       if Fraction(bad + count, population) > budget)
    probabilities = []
    for draws in range(unresolved + 1):
        samples = list(combinations(range(unresolved), draws))
        misses = sum(all(unit >= over_budget for unit in sample) for sample in samples)
        probability = Fraction(misses, len(samples))
        probabilities.append(probability)
        if probability <= risk:
            return "sample_residual", over_budget, probabilities
    raise AssertionError("exhausting the residual population must find a bad unit")


class ResidualSamplingTest(unittest.TestCase):
    def test_exhaustive_small_populations_against_exact_subset_oracle(self):
        for population in range(1, 8):
            budgets = {Fraction(step, 2 * population) for step in range(2 * population + 1)}
            for good in range(population + 1):
                for bad in range(population - good + 1):
                    for budget in sorted(budgets):
                        for risk in (0, Fraction(1, 9), Fraction(1, 3), Fraction(2, 3), 1):
                            with self.subTest(population=population, good=good, bad=bad, budget=budget, risk=risk):
                                status, threshold, probabilities = exact_oracle(population, good, bad, budget, risk)
                                result = PLAN(population, good, bad, budget, risk)
                                self.assertEqual(result["status"], status)
                                self.assertEqual(result["unresolved"], population - good - bad)
                                if probabilities is not None:
                                    self.assertEqual(result["minimum_over_budget_residual_bad"], threshold)
                                    self.assertEqual(result["draws"], len(probabilities) - 1)
                                    self.assertEqual(result["false_approval_upper"], str(probabilities[-1]))
                                    previous = str(probabilities[-2]) if len(probabilities) > 1 else None
                                    self.assertEqual(result["previous_false_approval_upper"], previous)

    def test_huge_population_and_single_bad_unit(self):
        population = 10**50
        result = PLAN(population, 0, 0, 0, "1/100")
        draws = 99 * population // 100
        self.assertEqual(result["draws"], draws)
        self.assertEqual(result["false_approval_upper"], "1/100")
        self.assertEqual(result["previous_false_approval_upper"], str(Fraction(population - draws + 1, population)))

    def test_huge_population_with_small_minimum_sample(self):
        population = 2**120
        result = PLAN(population, 0, 0, Fraction(population // 2 - 1, population), "1/1024")
        self.assertEqual(result["minimum_over_budget_residual_bad"], population // 2)
        self.assertEqual(result["draws"], 10)
        self.assertLessEqual(Fraction(result["false_approval_upper"]), Fraction(1, 1024))
        self.assertGreater(Fraction(result["previous_false_approval_upper"]), Fraction(1, 1024))

    def test_implicit_roster_uses_compact_exact_probability_outputs(self):
        population = 2**256
        bad = population // 65536 + 1
        original_counts = PLANNER["all_pass_counts"]

        def small_exact_only(unresolved, bad, draws):
            self.assertLessEqual(min(bad, draws), 64)
            return original_counts(unresolved, bad, draws)

        with patch.dict(PLAN.__globals__, {"all_pass_counts": small_exact_only}):
            result = PLAN(population, 0, 0, "1/65536", "1/100")
        self.assertEqual(result["draws"], 301803)
        self.assertEqual(result["minimum_over_budget_residual_bad"], bad)
        for field, draws in (("false_approval_upper", 301803), ("previous_false_approval_upper", 301802)):
            self.assertEqual(result[field], {"format": "binomial_ratio", "numerator": [population - bad, draws],
                                             "denominator": [population, draws]})

    def test_ambiguous_exact_threshold_uses_exact_comparison(self):
        population, bad, draws = 503, 137, 113
        exact = Fraction(comb(population - bad, draws), comb(population, draws))
        self.assertNotEqual(exact.denominator & (exact.denominator - 1), 0)
        exact_counts = Mock(wraps=PLANNER["all_pass_counts"])
        with patch.dict(PLAN.__globals__, {"all_pass_counts": exact_counts}):
            self.assertTrue(PLANNER["meets_risk"](population, bad, draws, exact))
        exact_counts.assert_called_once_with(population, bad, draws)
        budget = Fraction(bad - 1, population)
        equal = PLAN(population, 0, 0, budget, exact)
        self.assertEqual(equal["draws"], draws)
        self.assertEqual(Fraction(equal["false_approval_upper"]), exact)
        below = PLAN(population, 0, 0, budget, exact - Fraction(1, exact.denominator**2))
        self.assertEqual(below["draws"], draws + 1)

    def test_segmented_rounding_always_encloses_exact_product(self):
        for population, removed, factors in ((19, 2, 6), (43, 11, 27), (503, 137, 113)):
            exact = Fraction(comb(population - removed, factors), comb(population, factors))
            for scale in (8, 256, 2**128):
                for segments in (1, 3, factors):
                    with self.subTest(population=population, scale=scale, segments=segments):
                        lo, hi = PLANNER["all_pass_bounds"](population, removed, factors, scale, segments)
                        self.assertLessEqual(Fraction(lo, scale), exact)
                        self.assertGreaterEqual(Fraction(hi, scale), exact)

    def test_demonstration_population(self):
        result = PLAN(65536, 0, 0, "1/65536", "1/100")
        self.assertEqual(result["minimum_over_budget_residual_bad"], 2)
        self.assertEqual(result["draws"], 58982)

    def test_invalid_counts_and_inexact_risks(self):
        cases = (
            (0, 0, 0, 0, 0),
            (5, -1, 0, 0, 0),
            (5, True, 0, 0, 0),
            (5, 4, 2, 0, 0),
            (5, 0, 0, 0.01, 0),
            (5, 0, 0, 0, "1/0"),
            (5, 0, 0, 0, "3/2"),
        )
        for case in cases:
            with self.subTest(case=case), self.assertRaises(ValueError):
                PLAN(*case)

    def test_cli_uses_aggregate_counts(self):
        output = subprocess.check_output([
            sys.executable, "-B", str(SCRIPT), "--population", "12", "--certified-good", "2",
            "--certified-bad", "1", "--charge-budget", "1/6", "--false-approval-risk", "1/3",
        ])
        self.assertEqual(json.loads(output), PLAN(12, 2, 1, "1/6", "1/3"))


if __name__ == "__main__":
    unittest.main()
