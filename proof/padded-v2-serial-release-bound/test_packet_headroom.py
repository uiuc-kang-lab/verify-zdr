"""Check the audited maximum-per-tape packet frontier with exact arithmetic."""
from copy import deepcopy
from fractions import Fraction
from math import comb
import unittest

import packet_headroom


def census(population, good=0, bad=0):
    return {"population": population, "certified_good": good, "certified_bad": bad,
            "unresolved": population - good - bad}


def audited(exterior="0", uncovered="0", packet="1"):
    return {"exterior_loss": exterior, "uncovered_loss": uncovered, "packet_upper": packet}


class PacketHeadroom(unittest.TestCase):
    def test_quantized_frontier_and_minimum_draws(self):
        original = {**census(11, good=1, bad=1), "draws": 99, "charge_budget": "1/11",
                    "false_approval_risk": "1/7", "status": "sample_residual", "occurrences": [1]}
        before = deepcopy(original)
        report = packet_headroom.plan(original, audited("1/6", "1/7"), "1/2", "1/4")
        self.assertEqual(original, before)
        self.assertEqual(report["packet_headroom"], "4/21")
        self.assertEqual(report["maximum_allowed_bad"], 2)
        self.assertEqual(report["packet_budget"], "2/11")
        self.assertEqual(report["charge_budget"], "2/11")
        self.assertEqual(report["false_approval_risk"], "1/4")
        self.assertEqual(report["status"], "sample_residual")
        self.assertEqual(report["minimum_over_budget_residual_bad"], 2)
        self.assertNotIn("occurrences", report)
        self.assertIn("new_signed_precommitment", report["qualification"])
        self.assertLessEqual(Fraction(report["projected_gap_upper"]), Fraction(1, 2))
        self.assertGreater(Fraction(report["fixed_loss"]) + Fraction(3, 11), Fraction(1, 2))
        draws = report["draws"]
        self.assertEqual(draws, 5)
        self.assertEqual(Fraction(report["false_approval_upper"]), Fraction(comb(7, draws), comb(9, draws)))
        self.assertLessEqual(Fraction(report["false_approval_upper"]), Fraction(1, 4))
        self.assertGreater(Fraction(report["previous_false_approval_upper"]), Fraction(1, 4))

    def test_existing_audited_bound_already_fits_with_full_packet_frontier(self):
        report = packet_headroom.plan(census(10), audited("1/8", "1/8", "1/4"), "1/2", 0)
        self.assertEqual(report["status"], "already_fits_target")
        self.assertEqual(report["packet_headroom"], "1/4")
        self.assertEqual(report["maximum_allowed_bad"], 10)
        self.assertEqual(report["packet_budget"], "1")
        self.assertEqual(report["projected_gap_upper"], "1/2")
        self.assertEqual(report["draws"], 0)

    def test_unit_target_respects_clipping_even_when_fixed_costs_exceed_one(self):
        report = packet_headroom.plan(census(8), audited("5/4", "1/2"), 1, "1/100")
        self.assertEqual(report["fixed_loss"], "7/4")
        self.assertEqual(report["packet_headroom"], "-3/4")
        self.assertEqual(report["status"], "already_fits_target")
        self.assertEqual(report["maximum_allowed_bad"], 8)
        self.assertEqual(report["packet_budget"], "1")
        self.assertEqual(report["projected_gap_upper"], "1")
        self.assertEqual(report["draws"], 0)

    def test_fixed_costs_alone_can_make_the_target_infeasible(self):
        report = packet_headroom.plan(census(12, good=12), audited("1/2", "1/3", "0"), "4/5", "1/8")
        self.assertEqual(report["status"], "infeasible_fixed_costs")
        self.assertEqual(report["packet_headroom"], "-1/30")
        self.assertIsNone(report["maximum_allowed_bad"])
        self.assertIsNone(report["packet_budget"])
        self.assertIsNone(report["projected_gap_upper"])
        self.assertNotIn("draws", report)

    def test_census_status_is_preserved_and_budget_at_exact_headroom_has_no_slack(self):
        for good, bad, expected in ((9, 0, "budget_proven"), (0, 2, "budget_violated")):
            with self.subTest(expected=expected):
                report = packet_headroom.plan(census(10, good, bad), audited("1/10"), "1/5", "1/10")
                self.assertEqual(report["status"], expected)
                self.assertEqual(report["maximum_allowed_bad"], 1)
                self.assertEqual(report["packet_budget"], "1/10")
                if expected == "budget_proven":
                    self.assertEqual(report["draws"], 0)
                else:
                    self.assertNotIn("draws", report)
                self.assertEqual(report["projected_gap_upper"], "1/5" if expected == "budget_proven" else None)
        zero = packet_headroom.plan(census(4), audited("1/4"), "1/4", 0)
        self.assertEqual(zero["status"], "sample_residual")
        self.assertEqual(zero["maximum_allowed_bad"], 0)
        self.assertEqual(zero["draws"], 4)

    def test_small_population_frontier_matches_exact_clipped_cap_enumeration(self):
        targets = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1))
        exteriors = (Fraction(0), Fraction(1, 6), Fraction(1, 2), Fraction(5, 4))
        uncovered_values = (Fraction(0), Fraction(1, 7))
        packets = (Fraction(0), Fraction(1, 4), Fraction(1))
        risk = Fraction(1, 2)
        statuses = set()
        for size in range(1, 7):
            for good in range(size + 1):
                for bad in range(size - good + 1):
                    original = census(size, good, bad)
                    for exterior in exteriors:
                        for uncovered in uncovered_values:
                            fixed = exterior + uncovered
                            for packet in packets:
                                audit = audited(exterior, uncovered, packet)
                                for target in targets:
                                    eligible = [j for j in range(size + 1)
                                                if min(1, fixed + min(packet, Fraction(j, size))) <= target]
                                    frontier = max(eligible, default=None)
                                    report = packet_headroom.plan(original, audit, target, risk)
                                    status = report["status"]
                                    statuses.add(status)
                                    self.assertEqual(report["maximum_allowed_bad"], frontier)
                                    if frontier is None:
                                        self.assertEqual(status, "infeasible_fixed_costs")
                                    elif frontier == size:
                                        self.assertEqual(status, "already_fits_target")
                                        self.assertEqual(report["draws"], 0)
                                    elif bad > frontier:
                                        self.assertEqual(status, "budget_violated")
                                    elif size - good <= frontier:
                                        self.assertEqual(status, "budget_proven")
                                        self.assertEqual(report["draws"], 0)
                                    else:
                                        self.assertEqual(status, "sample_residual")
                                        residual = original["unresolved"]
                                        passing = residual - (frontier + 1 - bad)
                                        expected = next(
                                            n for n in range(residual + 1)
                                            if Fraction(comb(passing, n), comb(residual, n)) <= risk
                                        )
                                        self.assertEqual(report["draws"], expected)
        self.assertEqual(statuses, {"infeasible_fixed_costs", "already_fits_target", "budget_violated",
                                    "budget_proven", "sample_residual"})

    def test_invalid_counts_and_inexact_inputs_fail_closed(self):
        for original in ({**census(2), "unresolved": 1}, census(0), {**census(2), "certified_good": False}):
            with self.subTest(original=original), self.assertRaisesRegex(ValueError, "population partitioned"):
                packet_headroom.plan(original, audited(), 1, 1)
        for invalid in (audited(exterior=0.1), audited(uncovered="-1/10"), audited(packet="11/10")):
            with self.subTest(audit=invalid), self.assertRaises(ValueError):
                packet_headroom.plan(census(5), invalid, "1/2", "1/2")
        for target, risk in ((0.5, "1/10"), ("1/2", True)):
            with self.subTest(target=target, risk=risk), self.assertRaises(ValueError):
                packet_headroom.plan(census(5), audited(), target, risk)


if __name__ == "__main__":
    unittest.main()
