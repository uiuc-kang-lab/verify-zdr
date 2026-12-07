"""Exercise exact per-arm execution-law corrections on the audited tape support."""
from copy import deepcopy
from fractions import Fraction
import unittest

import execution_law_transfer as transfer


def arm(initial, *rounds):
    return {"initial_mismatch_upper": initial, "round_mismatch_uppers": list(rounds)}


def claims(real, ideal):
    return {"real": real, "ideal": ideal}


def audited(**caps):
    return {tape: {"clipped_gap_upper": cap} for tape, cap in caps.items()}


class ExecutionLawTransfer(unittest.TestCase):
    def test_no_rounds_uses_only_initial_mismatches(self):
        by_tape = {"selected": claims(arm("1/5"), arm("1/7"))}
        base = audited(selected="1/10")
        inputs = deepcopy((by_tape, base))
        result = transfer.compute(by_tape, base, 0, "31/70", [("selected", 1)])
        self.assertEqual((by_tape, base), inputs)
        self.assertEqual(result["status"], "conditional_on_qualified_execution_law_transfer")
        self.assertEqual(result["per_tape"]["selected"], {
            "modeled_clipped_gap_upper": "1/10",
            "mismatch_upper_by_arm": {"real": "1/5", "ideal": "1/7"},
            "raw_gap_upper": "31/70",
            "clipped_gap_upper": "31/70",
        })
        self.assertEqual(result["original_weighted_gap_upper"], "31/70")
        self.assertEqual(result["maximum_per_tape_gap_upper"], "31/70")
        self.assertTrue(result["fits_original_weighted_target_conditionally"])
        self.assertTrue(result["fits_maximum_target_conditionally"])

    def test_conditional_products_and_combined_gap_clip(self):
        by_tape = {"selected": claims(arm("1/5", "1/3", "1/4"), arm(0, 0, "1/10"))}
        row = transfer.compute(by_tape, audited(selected="2/5"), 2, 1, [("selected", 3)])["per_tape"]["selected"]
        self.assertEqual(row["mismatch_upper_by_arm"], {"real": "3/5", "ideal": "1/10"})
        self.assertEqual(row["raw_gap_upper"], "11/10")
        self.assertEqual(row["clipped_gap_upper"], "1")

    def test_repeated_tapes_zero_weight_and_zero_one_caps(self):
        tapes = [("a", 2), ("zero", 0), ("b", 1), ("a", 3), ("a", 0)]
        body = {"a": claims(arm("1/5", 0), arm("3/10", 0)),
                "b": claims(arm(0, 1), arm(0, 0))}
        result = transfer.compute(body, audited(a="1/10", b="1/5"), 1, Fraction(2, 3), tapes)
        self.assertEqual(set(result["per_tape"]), {"a", "b"})
        self.assertEqual(result["original_tape_mass"], 6)
        self.assertEqual(result["per_tape"]["a"]["clipped_gap_upper"], "3/5")
        self.assertEqual(result["per_tape"]["b"]["mismatch_upper_by_arm"], {"real": "1", "ideal": "0"})
        self.assertEqual(result["original_weighted_gap_upper"], "2/3")
        self.assertEqual(result["maximum_per_tape_gap_upper"], "1")
        self.assertTrue(result["fits_original_weighted_target_conditionally"])
        self.assertFalse(result["fits_maximum_target_conditionally"])

    def test_validation_covers_all_rounds_even_after_certain_mismatch(self):
        for invalid in (
            arm(1, 0),
            arm(1, 0, 0, 0),
            arm(1, 0, 0.0),
            arm(1, 0, True),
            arm(1, "-1/2", 0),
            arm(1, 0, "3/2"),
            {**arm(1, 0, 0), "extra": 1},
            {**arm(1, 0, 0), "round_mismatch_uppers": (0, 0)},
        ):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                transfer.compute({"a": claims(invalid, arm(0, 0, 0))}, audited(a=0), 2, 1, [("a", 1)])
        for bad_fuel in (False, -1, "2"):
            with self.subTest(fuel=bad_fuel), self.assertRaises(ValueError):
                transfer.compute({"a": claims(arm(0), arm(0))}, audited(a=0), bad_fuel, 1, [("a", 1)])

    def test_exact_original_support_and_exact_base_values_required(self):
        okay = claims(arm(0), arm(0))
        for by_tape, base, tapes in (
            ({}, audited(a=0), [("a", 1)]),
            ({"a": okay, "zero": okay}, audited(a=0), [("a", 1), ("zero", 0)]),
            ({"a": okay}, audited(a=0, zero=0), [("a", 1), ("zero", 0)]),
            ({"a": {"real": arm(0)}}, audited(a=0), [("a", 1)]),
            ({"a": okay}, audited(a=0.0), [("a", 1)]),
            ({"a": okay}, {"a": {}}, [("a", 1)]),
            ({"a": okay}, audited(a=1), [("a", 0)]),
        ):
            with self.subTest(by_tape=by_tape, tape_weights=tapes), self.assertRaises(ValueError):
                transfer.compute(by_tape, base, 0, 1, tapes)


if __name__ == "__main__":
    unittest.main()
