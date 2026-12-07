"""Compare joint weighted packet planning with a direct search over feasible signed maps."""
from fractions import Fraction
from itertools import product
import unittest

import host_law_intervals
import joint_packet_plan as joint


def census(size, bad=0):
    return joint.SAMPLING["plan"](size, 0, bad, 0, "1/10")


def audited(fixed, known):
    return {"exterior_loss": str(fixed), "uncovered_loss": "0", "packet_upper": str(known)}


class JointPacketPlan(unittest.TestCase):
    def test_independent_coordinate_maxima_can_overspend_the_shared_target(self):
        tapes = [("a", 1), ("b", 1)]
        plans = {t: census(10) for t, _ in tapes}
        records = {t: audited(0, 1) for t in plans}
        choices = joint.WEIGHTED["plan"](tapes, plans, records, "3/10", "1/10")
        self.assertEqual([choices[t]["packet_budget"] for t in plans], ["3/5", "3/5"])
        proposed = joint.plan(tapes, plans, records, "3/10", "1/10")
        self.assertEqual(proposed["minimum_packet_cap"], 3)
        self.assertEqual(proposed["charge_budget_by_tape"], {"a": "3/10", "b": "3/10"})
        self.assertEqual(proposed["original_weighted_gap_upper"], "3/10")
        self.assertEqual(proposed["next_floor_gap_upper"], "2/5")

    def test_shared_floor_against_all_census_consistent_vectors(self):
        tapes = [("a", 2), ("c", 0), ("b", 2), ("a", 1)]
        for size, bad_a, target_units, (fixed_a, known_b) in product(
                range(1, 5), range(2), range(9), [(0, 1), (Fraction(3, 4), Fraction(1, 3))]):
            target = Fraction(target_units, 8)
            plans = {"a": census(size, bad_a), "b": census(size)}
            records = {"a": audited(fixed_a, 1), "b": audited(0, known_b)}
            result = joint.plan(tapes, plans, records, target, "1/10")

            def projected(a, b):
                return (3 * min(1, fixed_a + Fraction(a, size)) + 2 * min(known_b, Fraction(b, size))) / Fraction(5)

            vectors = [(a, b) for a in range(bad_a, size + 1) for b in range(size + 1)]
            feasible = [(a, b) for a, b in vectors if projected(a, b) <= target]
            with self.subTest(size=size, target=target, bad=bad_a, fixed=fixed_a, known=known_b):
                self.assertEqual(Fraction(result["minimum_possible_envelope_gap_upper"]), min(
                    projected(a, b) for a, b in vectors))
                if not feasible:
                    self.assertEqual(result["status"], "infeasible_with_known_failures")
                    self.assertIsNone(result["charge_budget_by_tape"])
                    continue
                floor = max(min(pair) for pair in feasible)
                self.assertEqual(result["minimum_packet_cap"], floor)
                caps = [Fraction(result["charge_budget_by_tape"][t]) * size for t in ("a", "b")]
                self.assertIn(tuple(caps), feasible)
                self.assertEqual(min(caps), floor)
                self.assertEqual(projected(*caps), Fraction(result["original_weighted_gap_upper"]))
                if floor < size:
                    self.assertGreater(Fraction(result["next_floor_gap_upper"]), target)
                else:
                    self.assertIsNone(result["next_floor_gap_upper"])

    def test_equal_charge_plateau_removes_draws_and_preserves_the_cap(self):
        plans = {"a": census(10), "b": census(10)}
        records = {"a": audited(0, 0), "b": audited(0, 1)}
        r = joint.plan([("a", 1), ("b", 1)], plans, records, "1/10", 0)
        self.assertEqual(r["charge_budget_by_tape"], {"a": "1", "b": "1/5"})
        self.assertEqual(r["total_draws"], 8)
        self.assertEqual(r["draws_by_tape"], {"a": 0, "b": 8})

    def test_changes_in_host_probabilities_can_require_more_packet_evidence(self):
        tapes = [("a", 3), ("b", 1)]
        plans = {"a": census(4), "b": census(4)}
        audit = {"a": audited(0, 0), "b": audited(0, 1)}
        intervals = {"by_tape": {"a": {"lower": "1/2", "upper": "3/4"},
                                 "b": {"lower": "1/4", "upper": "1/2"}},
                     "other": {"lower": "0", "upper": "0"}}
        target = Fraction(1, 4)
        upper = host_law_intervals.prepare(intervals, plans)
        nominal = joint.plan(tapes, plans, audit, target, 0)
        robust = joint.plan(tapes, plans, audit, target, 0, worst_law=upper)
        self.assertEqual(nominal["minimum_packet_cap"], 4)
        self.assertEqual(robust["minimum_packet_cap"], 2)
        self.assertEqual(robust["charge_budget_by_tape"], {"a": "1", "b": "1/2"})
        self.assertEqual(robust["worst_gap_upper"], "1/4")
        self.assertEqual(robust["next_floor_gap_upper"], "3/8")
        self.assertEqual(robust["total_draws"], 2)

    def test_interval_floors_match_enumeration_of_maps_and_laws(self):
        tapes = [("a", 2), ("b", 1)]
        intervals = {"by_tape": {"a": {"lower": "1/4", "upper": "3/4"},
                                 "b": {"lower": 0, "upper": "3/4"}},
                     "other": {"lower": "0", "upper": "1/4"}}
        laws = [(a, b, 4-a-b) for a in range(1, 4) for b in range(4) if 0 <= 4-a-b <= 1]
        audit = {"a": audited(0, "1/3"), "b": audited("1/4", 1)}
        for n, bad, target_num in product(range(1, 5), range(2), range(9)):
            plans = {"a": census(n), "b": census(n, bad)}
            target = Fraction(target_num, 8)
            upper = host_law_intervals.prepare(intervals, plans)
            result = joint.plan(tapes, plans, audit, target, "1/10", worst_law=upper)

            def score(ca, cb):
                x = min(Fraction(1, 3), Fraction(ca, n))
                y = min(1, Fraction(1, 4) + Fraction(cb, n))
                return max((wa*x + wb*y + wo)/4 for wa, wb, wo in laws)

            feasible = [(a, b) for a in range(n+1) for b in range(bad, n+1) if score(a, b) <= target]
            with self.subTest(n=n, bad=bad, target=target):
                self.assertEqual(result["minimum_packet_cap"], max((min(pair) for pair in feasible), default=None))
                if feasible:
                    caps = tuple(n * Fraction(result["charge_budget_by_tape"][t]) for t in ("a", "b"))
                    self.assertIn(caps, feasible)
                    self.assertEqual(Fraction(result["worst_gap_upper"]), score(*caps))
                else:
                    self.assertGreater(Fraction(result["minimum_possible_envelope_gap_upper"]), target)

    def test_unequal_roster_sizes(self):
        with self.assertRaisesRegex(ValueError, "shared original roster"):
            joint.plan([("a", 1), ("b", 1)], {"a": census(1), "b": census(2)},
                       {"a": audited(0, 1), "b": audited(0, 1)}, 0, 0)
