"""Exercise exact reviewed native-cut rate checks on audited attachment mass."""

from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest

HERE = Path(__file__).resolve().parent
REVIEW = runpy.run_path(str(HERE / "release_review.py"))
PRICING = SimpleNamespace(**runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py")))
RATE_FIELD = REVIEW["NATIVE_CUT_KIND_RATES"]


class NativeCutRatesTest(unittest.TestCase):
    def setUp(self):
        self.attached = {
            "original_weight": 12,
            "native_cut_weights": {
                "kind_intervals": {
                    "returned_response": {"lower": 4, "upper": 7},
                    "terminal_receive": {"lower": 3, "upper": 6},
                    "pending_receive": {"lower": 2, "upper": 5},
                },
            },
        }
        self.rates = {
            "returned_response": "8/24", "terminal_receive": "1/4",
            "pending_receive": "1/6", "other": "1/4",
        }

    def check(self, rates=None, attached=None):
        return REVIEW["check_native_cut_rates"](
            self.rates if rates is None else rates, self.attached if attached is None else attached, PRICING)

    def test_returns_normalized_exact_rates_on_interval_boundaries(self):
        self.assertEqual(self.check(), {**self.rates, "returned_response": "1/3"})
        upper = {**self.rates, "returned_response": "7/12", "other": 0}
        self.assertEqual(self.check(upper), {**upper, "other": "0"})
        fractional = {**self.rates, "returned_response": "3/8", "other": "5/24"}
        self.assertEqual(self.check(fractional), fractional)

    def test_rejects_inexact_or_out_of_range_probabilities(self):
        for value in (True, None, 0.25, "0.25", "-1/4", "1/0", "2/1"):
            with self.subTest(value=value):
                with self.assertRaisesRegex(ValueError, "exact rational|expected a probability"):
                    self.check({**self.rates, "other": value})

    def test_rejects_wrong_fields_or_otherwise_individually_compatible_wrong_sum(self):
        with self.assertRaisesRegex(ValueError, "wrong fields"):
            self.check({kind: rate for kind, rate in self.rates.items() if kind != "other"})
        with self.assertRaisesRegex(ValueError, "wrong fields"):
            self.check({**self.rates, "unknown": "0"})
        with self.assertRaisesRegex(ValueError, "sum exactly to one"):
            self.check({**self.rates, "other": "1/5"})

    def test_rejects_each_kind_below_a_verified_lower_bound(self):
        cases = (
            ("returned_response", {"returned_response": "1/4", "terminal_receive": "1/3"}),
            ("terminal_receive", {"terminal_receive": "1/6", "pending_receive": "1/4"}),
            ("pending_receive", {"pending_receive": "1/12", "returned_response": "5/12"}),
        )
        for kind, changes in cases:
            with self.subTest(kind=kind):
                with self.assertRaisesRegex(ValueError, f"{kind} is outside"):
                    self.check({**self.rates, **changes})

    def test_rejects_kind_above_its_interval_and_other_above_residual(self):
        above = {"returned_response": "2/3", "terminal_receive": "1/6",
                 "pending_receive": "1/6", "other": 0}
        with self.assertRaisesRegex(ValueError, "returned_response is outside"):
            self.check(above)
        other = {**self.rates, "returned_response": "1/4", "other": "1/3"}
        with self.assertRaisesRegex(ValueError, "other exceeds unknown residual"):
            self.check(other)

    def test_requires_positive_original_mass_and_audited_intervals(self):
        with self.assertRaisesRegex(ValueError, "positive original attachment weight"):
            self.check(attached={**self.attached, "original_weight": 0})
        with self.assertRaisesRegex(ValueError, "audited native cut kind intervals"):
            self.check(attached={"original_weight": 12})
        invalid = {
            **self.attached["native_cut_weights"]["kind_intervals"],
            "returned_response": {"lower": False, "upper": 7},
        }
        with self.assertRaisesRegex(ValueError, "invalid native cut weight interval"):
            self.check(attached={"original_weight": 12, "native_cut_weights": {"kind_intervals": invalid}})

    def test_reviewed_law_preserves_evidence_pins_with_optional_rates(self):
        context = {"orientation": "real", "host_tape_sha256": "4" * 64}
        pins = {"original_conditional_law_sha256": "1" * 64,
                "execution_correspondence_sha256": "2" * 64}
        law = {"format": REVIEW["ARM_LAW"], "context": context, **pins}
        verify = REVIEW["verify_law"]
        self.assertEqual(verify(law, context, PRICING), pins)
        self.assertEqual(verify({**law, RATE_FIELD: self.rates}, context, PRICING), pins)
        coverage = {REVIEW["ALL_POLICY_COVERAGE"]: "3" * 64}
        self.assertEqual(verify({**law, **coverage, RATE_FIELD: self.rates}, context, PRICING, all_policy=True),
                         {**pins, **coverage})
        with self.assertRaisesRegex(ValueError, "sum exactly to one"):
            verify({**law, RATE_FIELD: {**self.rates, "other": 0}}, context, PRICING)
        with self.assertRaisesRegex(ValueError, "wrong fields"):
            verify({**law, RATE_FIELD: self.rates, "cut_kind_rates": self.rates}, context, PRICING)


    def test_original_tape_mixture_uses_each_conditional_denominator(self):
        audit = runpy.run_path(str(HERE / "attachment_audit.py"))

        def arm(total, kind, matched):
            residual = total - matched
            intervals = {k: {"lower": matched if k == kind else 0,
                             "upper": total if k == kind else residual} for k in audit["NATIVE_KINDS"]}
            return {"original_weight": total, "native_cut_weights": {"kind_intervals": intervals,
                    "typed_only": residual, "absent": 0}}

        prices = {
            "a": {"audited_original_attachments": {"real": arm(2, "returned_response", 1),
                                                   "ideal": arm(8, "terminal_receive", 8)}},
            "b": {"audited_original_attachments": {"real": arm(10, "pending_receive", 8),
                                                   "ideal": arm(3, "pending_receive", 0)}},
        }
        tapes = [("a", 2), ("b", 2), ("zero", 0), ("a", 1)]
        report = audit["mixture_intervals"](tapes, prices, ("real", "ideal"))
        self.assertEqual(report["real"], {
            "returned_response": {"lower": "3/10", "upper": "17/25"},
            "pending_receive": {"lower": "8/25", "upper": "7/10"},
            "terminal_receive": {"lower": "0", "upper": "19/50"},
            "other": {"lower": "0", "upper": "19/50"},
        })
        self.assertEqual(report["ideal"]["terminal_receive"], {"lower": "3/5", "upper": "1"})
        self.assertEqual(report["ideal"]["other"], {"lower": "0", "upper": "2/5"})


if __name__ == "__main__":
    unittest.main()
