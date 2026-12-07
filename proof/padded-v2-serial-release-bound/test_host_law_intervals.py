"""Compare exact common-law interval optimization with exhaustive allocation."""
from fractions import Fraction
from itertools import product
import unittest

import host_law_intervals


def interval(lower, upper):
    return {"lower": lower, "upper": upper}


def caps(**values):
    return {key: {"clipped_gap_upper": value} for key, value in values.items()}


class HostLawIntervals(unittest.TestCase):
    def test_maximizing_law_charges_other_and_preserves_all_original_keys(self):
        intervals = {
            "by_tape": {"slow": interval("1/10", "1/2"), "fast": interval("1/5", "4/5"),
                        "idle": interval("0", "1/4")},
            "other": interval("0", "1/5"),
        }
        audit = caps(slow="3/4", fast="1/4", idle="0")
        report = host_law_intervals.evaluate(intervals, audit, "5/8")
        self.assertEqual(report["status"], "conditional_on_qualified_common_host_law_intervals")
        self.assertEqual(report["worst_gap_upper"], "13/20")
        self.assertEqual(report["dual_threshold"], "1/4")
        self.assertEqual(report["dual_gap_upper"], "13/20")
        self.assertFalse(report["fits_target_conditionally"])
        self.assertEqual(report["other_gap_upper"], "1")
        self.assertEqual(report["maximizing_common_host_law"],
                         {"by_tape": {"slow": "1/2", "fast": "3/10", "idle": "0"}, "other": "1/5"})
        equality = host_law_intervals.evaluate(intervals, audit, Fraction(13, 20))
        self.assertTrue(equality["fits_target_conditionally"])

    def test_fully_off_support_and_single_normalized_law(self):
        original = caps(a="2/5")
        row = host_law_intervals.evaluate({"by_tape": {"a": interval(0, 1)}, "other": interval(1, 1)}, original, 1)
        self.assertEqual(row["maximizing_common_host_law"], {"by_tape": {"a": "0"}, "other": "1"})
        self.assertEqual(row["worst_gap_upper"], "1")
        row = host_law_intervals.evaluate({"by_tape": {"a": interval(1, 1)}, "other": interval(0, 1)}, original, "2/5")
        self.assertEqual(row["maximizing_common_host_law"], {"by_tape": {"a": "1"}, "other": "0"})
        self.assertTrue(row["fits_target_conditionally"])
        self.assertEqual(row["dual_threshold"], "1")
        self.assertEqual(row["dual_gap_upper"], "2/5")

    def test_rejects_missing_support_nonrational_and_infeasible_inputs(self):
        audit = caps(a="0")
        for intervals in (
            {"by_tape": {}, "other": interval(0, 1)},
            {"by_tape": {"a": interval(0, 1), "extra": interval(0, 1)}, "other": interval(0, 1)},
            {"by_tape": {"a": interval("2/3", "1/3")}, "other": interval(0, 1)},
            {"by_tape": {"a": interval(0.0, 1)}, "other": interval(0, 1)},
            {"by_tape": {"a": interval(0, "1/3")}, "other": interval(0, "1/3")},
            {"by_tape": {"a": interval("2/3", 1)}, "other": interval("2/3", 1)},
            {"by_tape": {"a": interval(0, 1)}, "other": {"lower": 0, "upper": 1, "extra": 0}},
        ):
            with self.subTest(intervals=intervals), self.assertRaises(ValueError):
                host_law_intervals.evaluate(intervals, audit, "1/2")
        valid = {"by_tape": {"a": interval(0, 1)}, "other": interval(0, 1)}
        for invalid in (caps(a=True), caps(a="2"), {"a": {}}):
            with self.subTest(audit=invalid), self.assertRaises(ValueError):
                host_law_intervals.evaluate(valid, invalid, 1)
        with self.assertRaises(ValueError):
            host_law_intervals.evaluate(valid, audit, 0.2)

    def test_prepared_upper_reuses_qualified_intervals_across_caps(self):
        intervals = {"by_tape": {"a": interval("1/5", "4/5"), "b": interval("1/5", "4/5")},
                     "other": interval(0, "1/5")}
        upper = host_law_intervals.prepare(intervals, ("a", "b"))
        for a, b in ((Fraction(1, 2), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))):
            report = host_law_intervals.evaluate(intervals, caps(a=a, b=b), "1/2")
            self.assertEqual(upper({"a": a, "b": b}), Fraction(report["worst_gap_upper"]))
        intervals["other"]["upper"] = "malformed"
        self.assertEqual(upper({"a": Fraction(0), "b": Fraction(0)}), Fraction(1, 5))
        with self.assertRaises(ValueError):
            upper({"a": Fraction(0)})
        with self.assertRaises(ValueError):
            host_law_intervals.prepare(intervals, ("a", "a", "b"))

    def test_every_small_interval_box_matches_exact_finite_oracle(self):
        denominator = 4
        grid = [Fraction(i, denominator) for i in range(denominator + 1)]
        original_names = ("a", "b")
        allocations = [(a, b, 1 - a - b) for a, b in product(grid, repeat=2) if a + b <= 1]
        endpoints = [(lo, hi) for lo, hi in product(grid, repeat=2) if lo <= hi]
        values = (Fraction(0), Fraction(1, 3), Fraction(1))
        for box in product(endpoints, repeat=3):
            allowed = [law for law in allocations if all(lo <= w <= hi for (lo, hi), w in zip(box, law))]
            intervals = {"by_tape": dict(zip(original_names, (interval(*pair) for pair in box[:2]))),
                         "other": interval(*box[2])}
            if not allowed:
                with self.assertRaises(ValueError):
                    host_law_intervals.evaluate(intervals, caps(a="0", b="0"), "1/2")
                continue
            for a, b in product(values, repeat=2):
                report = host_law_intervals.evaluate(intervals, caps(a=a, b=b), "1/2")
                worst = max(p * a + q * b + r for p, q, r in allowed)
                law = report["maximizing_common_host_law"]
                witness = tuple(Fraction(law["by_tape"][key]) for key in original_names) + (Fraction(law["other"]),)
                self.assertIn(witness, allowed)
                self.assertEqual(witness[0] * a + witness[1] * b + witness[2], worst)
                self.assertEqual(Fraction(report["worst_gap_upper"]), worst)
                theta = Fraction(report["dual_threshold"])
                coefficients = (a, b, Fraction(1))
                dual = theta + sum((coef - theta) * (hi if coef >= theta else lo)
                                   for coef, (lo, hi) in zip(coefficients, box))
                self.assertEqual(Fraction(report["dual_gap_upper"]), dual)
                self.assertEqual(dual, worst)
                for weight, coef, (lo, hi) in zip(witness, coefficients, box):
                    if coef < theta:
                        self.assertEqual(weight, lo)
                    if coef > theta:
                        self.assertEqual(weight, hi)
                if sum(lo for lo, _ in box) == 1:
                    self.assertEqual(theta, 1)
                self.assertEqual(report["fits_target_conditionally"], worst <= Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
