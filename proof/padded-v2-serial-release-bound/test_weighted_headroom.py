"""Compare the assessed weighted frontier against an exact finite oracle."""
from copy import deepcopy
from fractions import Fraction
from math import comb
import unittest

import weighted_headroom


def signed(population, good, bad, cap):
    return {"population": population, "certified_good": good, "certified_bad": bad,
            "unresolved": population - good - bad, "maximum_allowed_bad": cap}


def audited(exterior, uncovered, packet):
    return {"exterior_loss": exterior, "uncovered_loss": uncovered, "packet_upper": packet}


class WeightedHeadroom(unittest.TestCase):
    def test_duplicate_tape_weights_and_repair_of_selected_witnessed_violation(self):
        tapes = [("a", 2), ("b", 1), ("a", 3), ("zero", 0)]
        plans = {"a": signed(10, 0, 2, 1), "b": signed(10, 0, 2, 2)}
        audit = {"a": audited("1/10", 0, 1), "b": audited("1/4", 0, "1/2")}
        before = deepcopy((tapes, plans, audit))
        report = weighted_headroom.plan(tapes, plans, audit, "1/2", "1/10")
        self.assertEqual((tapes, plans, audit), before)
        self.assertEqual(list(report), ["a", "b"])
        selected = report["a"]
        self.assertTrue(selected["current_signed_budget_violated"])
        self.assertEqual(selected["original_tape_mass"], 6)
        self.assertEqual(selected["selected_tape_weight"], 5)
        self.assertEqual(selected["other_weighted_gap_contribution"], "3/40")
        self.assertEqual(selected["local_target"], "51/100")
        self.assertEqual(selected["maximum_allowed_bad"], 4)
        self.assertEqual(selected["packet_budget"], "2/5")
        self.assertEqual(selected["projected_gap_upper"], "1/2")
        self.assertEqual(selected["projected_weighted_gap_upper"], "59/120")
        self.assertEqual(selected["status"], "sample_residual")
        other = report["b"]
        self.assertEqual(other["status"], "other_tape_budget_violated")
        self.assertEqual(other["other_witnessed_violation_count"], 1)
        self.assertIsNone(other["packet_budget"])
        self.assertIsNone(other["projected_weighted_gap_upper"])
        self.assertNotIn("draws", other)

    def test_other_contribution_can_exhaust_target_and_allowance_clamps_at_one(self):
        tapes = [("small", 1), ("large", 3)]
        plans = {"small": signed(10, 0, 0, 0), "large": signed(10, 0, 0, 0)}
        audit = {"small": audited(0, 0, 1), "large": audited("1/2", 0, 1)}
        low = weighted_headroom.plan(tapes, plans, audit, "1/4", 0)["small"]
        self.assertEqual(low["status"], "infeasible_other_tapes")
        self.assertEqual(low["nominal_local_target"], "-1/2")
        self.assertIsNone(low["local_target"])
        self.assertIsNone(low["projected_weighted_gap_upper"])
        high = weighted_headroom.plan(tapes, plans, audit, "3/4", 0)["small"]
        self.assertEqual(high["nominal_local_target"], "3/2")
        self.assertEqual(high["local_target"], "1")
        self.assertEqual(high["status"], "already_fits_target")
        self.assertEqual(high["draws"], 0)
        self.assertEqual(high["projected_weighted_gap_upper"], "5/8")

    def test_two_witnessed_violations_block_both_single_tape_plans(self):
        tapes = [("a", 1), ("b", 2), ("b", 3)]
        plans = {tape: signed(5, 0, 1, 0) for tape in ("a", "b")}
        audit = {tape: audited(0, 0, 0) for tape in ("a", "b")}
        report = weighted_headroom.plan(tapes, plans, audit, 1, 0)
        for row in report.values():
            self.assertEqual(row["status"], "other_tape_budget_violated")
            self.assertTrue(row["current_signed_budget_violated"])
            self.assertEqual(row["other_witnessed_violation_count"], 1)
            self.assertIsNone(row["nominal_local_target"])
            self.assertIsNone(row["projected_weighted_gap_upper"])

    def test_rejects_invalid_support_and_counts(self):
        plan = {"a": signed(4, 0, 0, 1)}
        audit = {"a": audited(0, 0, 1)}
        for tapes, plans, bounds in (
            ([("a", 0)], plan, audit),
            ([("a", True)], plan, audit),
            ([("a", 1), ("b", 1)], plan, audit),
            ([("a", 1)], {"a": {**plan["a"], "maximum_allowed_bad": 5}}, audit),
            ([("a", 1)], {"a": {**plan["a"], "unresolved": 3}}, audit),
        ):
            with self.subTest(tapes=tapes, plans=plans), self.assertRaises(ValueError):
                weighted_headroom.plan(tapes, plans, bounds, "1/2", "1/4")

    def test_exact_small_rational_oracle_with_original_signed_caps(self):
        risk = Fraction(1, 2)
        statuses = set()
        for size in (1, 3, 4):
            for good in range(size + 1):
                for bad in range(size - good + 1):
                    for signed_cap in (0, size):
                        for other_bad in (0, 1):
                            for other_cap in (0, 2):
                                for fixed in (Fraction(0), Fraction(1, 4), Fraction(5, 4)):
                                    for packet in (Fraction(0), Fraction(2, 3), Fraction(1)):
                                        for target in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1)):
                                            tapes = [("a", 1), ("b", 2), ("a", 2), ("zero", 0)]
                                            plans = {"a": signed(size, good, bad, signed_cap),
                                                     "b": signed(3, 0, other_bad, other_cap)}
                                            audit = {"a": audited(fixed, 0, packet), "b": audited(0, "1/5", "1/2")}
                                            row = weighted_headroom.plan(tapes, plans, audit, target, risk)["a"]
                                            status = row["status"]
                                            statuses.add(status)
                                            if other_bad > other_cap:
                                                self.assertEqual(status, "other_tape_budget_violated")
                                                self.assertIsNone(row["packet_budget"])
                                                self.assertIsNone(row["projected_weighted_gap_upper"])
                                                continue
                                            other = min(1, Fraction(1, 5) + min(Fraction(1, 2), Fraction(other_cap, 3)))

                                            def evaluate(cap):
                                                return (3 * min(1, fixed + min(packet, Fraction(cap, size))) + 2 * other) / 5

                                            frontier = max((cap for cap in range(size + 1) if evaluate(cap) <= target),
                                                           default=None)
                                            self.assertEqual(row["maximum_allowed_bad"], frontier)
                                            if frontier is None:
                                                self.assertIn(status, {"infeasible_other_tapes", "infeasible_fixed_costs"})
                                            elif frontier == size or size - good <= frontier:
                                                self.assertEqual(row["draws"], 0)
                                            elif bad > frontier:
                                                self.assertEqual(status, "budget_violated")
                                            else:
                                                residual = size - good - bad
                                                passing = residual - (frontier + 1 - bad)
                                                draws = next(n for n in range(residual + 1)
                                                             if Fraction(comb(passing, n), comb(residual, n)) <= risk)
                                                self.assertEqual(status, "sample_residual")
                                                self.assertEqual(row["draws"], draws)
                                            if row["projected_weighted_gap_upper"] is not None:
                                                self.assertEqual(Fraction(row["projected_weighted_gap_upper"]), evaluate(frontier))
        self.assertEqual(statuses, {"already_fits_target", "budget_proven", "budget_violated", "sample_residual",
                                    "infeasible_fixed_costs", "infeasible_other_tapes", "other_tape_budget_violated"})


if __name__ == "__main__":
    unittest.main()
