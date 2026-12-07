from fractions import Fraction
from hashlib import sha256
from itertools import product
import unittest

from compute import CHECKED_SCOPE, CHECKED_STATUS, aggregate


def pin(label):
    return sha256(label.encode()).hexdigest()


FIRST, SECOND, ZERO = (pin(f"private tape {index}") for index in range(3))
INSTALL = pin("public installation: code, route, and seed law")
ENVIRONMENTS = {FIRST: pin("fixed deterministic environment a"), SECOND: pin("fixed deterministic environment b")}
TAPES = [(FIRST, 2), (ZERO, 0), (SECOND, 1), (FIRST, 1)]


def checked(tape, cap, signed=None, **changes):
    result = {
        "scope": CHECKED_SCOPE,
        "status": CHECKED_STATUS,
        "installation_sha256": INSTALL,
        "environment_sha256": ENVIRONMENTS[tape],
        "limit": 5,
        "original_weighted_gap_upper": cap,
        # The host rank can have the same identifier, but its gap is unrelated.
        "per_tape": {tape: {"gap_upper": "1"}},
    }
    if signed is not None:
        result["original_weighted_real_minus_installed"] = {"lower": signed[0], "upper": signed[1]}
    return {**result, **changes}


def replay(reports, **changes):
    options = {"installation_sha256": INSTALL, "limit": 5, "environment_by_tape": ENVIRONMENTS, "target": "1/5"}
    return aggregate(changes.pop("tapes", TAPES), reports, **{**options, **changes})


class PrivateEnvironmentMixture(unittest.TestCase):
    def test_directional_mixture_preserves_original_private_coin_occurrences(self):
        reports = {FIRST: checked(FIRST, "2/5", ("1/5", "2/5")),
                   SECOND: checked(SECOND, "1", ("-1", "-3/5"))}
        result = replay(reports)
        self.assertEqual(result["original_private_tapes"], [
            {"private_tape_sha256": tape, "weight": weight} for tape, weight in TAPES])
        self.assertEqual(result["original_private_tape_mass"], 4)
        self.assertEqual(set(result["per_private_tape"]), {FIRST, SECOND})
        self.assertEqual(result["per_private_tape"][FIRST]["original_weight"], 3)
        self.assertEqual(result["per_private_tape"][SECOND]["original_weight"], 1)
        self.assertEqual(result["private_weighted_real_minus_installed"], {"lower": "-1/10", "upper": "3/20"})
        self.assertEqual(result["original_private_weighted_gap_upper"], "3/20")
        self.assertEqual(result["maximum_private_component_gap_upper"], "1")
        self.assertTrue(result["fits_original_private_weighted_target_conditionally"])
        self.assertFalse(result["fits_maximum_private_component_target_conditionally"])

    def test_null_and_symmetric_reports_use_appropriate_fallback(self):
        reports = {FIRST: checked(FIRST, "2/5", ("1/5", "2/5")), SECOND: None}
        result = replay(reports)
        self.assertEqual(result["private_weighted_real_minus_installed"], {"lower": "-1/10", "upper": "11/20"})
        self.assertEqual(result["per_private_tape"][SECOND]["basis"], "unqualified_private_tape")
        self.assertEqual(result["per_private_tape"][SECOND]["gap_upper"], "1")
        reports[SECOND] = checked(SECOND, "1/2")
        result = replay(reports)
        self.assertEqual(result["private_weighted_real_minus_installed"], {"lower": "1/40", "upper": "17/40"})
        self.assertEqual(result["per_private_tape"][SECOND]["basis"], "symmetric_gap_upper")
        self.assertEqual(result["maximum_private_component_gap_upper"], "1/2")

    def test_matches_extremal_choices_over_both_original_environments(self):
        grid = (-1, Fraction(-1, 3), 0, Fraction(2, 3), 1)
        intervals = [(lo, hi) for lo in grid for hi in grid if lo <= hi]
        large = 1 << 240
        for first, second in product(intervals, repeat=2):
            report = replay(
                {tape: checked(tape, max(-lo, hi), (lo, hi))
                 for tape, (lo, hi) in ((FIRST, first), (SECOND, second))},
                tapes=[(FIRST, large), (SECOND, large), (FIRST, 2 * large)],
            )
            corners = [(3 * a + b) / Fraction(4) for a, b in product(first, second)]
            self.assertEqual(report["private_weighted_real_minus_installed"],
                             {"lower": str(min(corners)), "upper": str(max(corners))})
            self.assertEqual(report["original_private_weighted_gap_upper"], str(max(map(abs, corners))))

    def test_reject_malformed_or_crossed_component_reports(self):
        good = checked(FIRST, "1/2")
        for updates, error in (
            ({"installation_sha256": FIRST}, "changes the original installed rule"),
            ({"limit": 6}, "changes the original installed rule"),
            ({"limit": True}, "changes the original installed rule"),
            ({"environment_sha256": ENVIRONMENTS[SECOND]}, "changes the selected environment"),
            ({"status": "unreviewed"}, "expected a checked installed"),
            ({"original_weighted_gap_upper": 0.5}, "exact rational"),
            ({"original_weighted_gap_upper": "3/2"}, "expected a probability"),
            ({"original_weighted_real_minus_installed": {"lower": "0"}}, "exact lower and upper"),
            ({"original_weighted_real_minus_installed": {"lower": "3/4", "upper": "1/2"}}, "invalid component"),
            ({"original_weighted_real_minus_installed": {"lower": "-2", "upper": "1/2"}}, "invalid component"),
            ({"original_weighted_real_minus_installed": {"lower": "0", "upper": "1/4"}}, "inconsistent"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                replay({FIRST: {**good, **updates}, SECOND: None})

    def test_input_requires_exact_positive_private_support_and_valid_naturals(self):
        reports = {FIRST: None, SECOND: None}
        for values in ({FIRST: None}, {**reports, ZERO: None}):
            with self.assertRaisesRegex(ValueError, "exactly the original positive private tapes"):
                replay(values)
        with self.assertRaisesRegex(ValueError, "exactly the original positive private tapes"):
            replay(reports, environment_by_tape={FIRST: ENVIRONMENTS[FIRST]})
        with self.assertRaisesRegex(ValueError, "selected original environment"):
            replay(reports, environment_by_tape={**ENVIRONMENTS, SECOND: "invalid"})
        for tapes, error in (([(FIRST, 0)], "positive total"),
                             ([(FIRST, -1)], "nonnegative integer"),
                             ([(FIRST, True)], "nonnegative integer")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                replay(reports, tapes=tapes)
        with self.assertRaisesRegex(ValueError, "mixture target"):
            replay(reports, target=0.5)

    def test_null_limit_uses_only_null_limit_reports(self):
        reports = {FIRST: checked(FIRST, "0", limit=None), SECOND: checked(SECOND, "0", limit=None)}
        self.assertEqual(replay(reports, limit=None)["original_private_weighted_gap_upper"], "0")
        reports[FIRST].pop("limit")
        with self.assertRaisesRegex(ValueError, "changes the original installed rule"):
            replay(reports, limit=None)


if __name__ == "__main__":
    unittest.main()
