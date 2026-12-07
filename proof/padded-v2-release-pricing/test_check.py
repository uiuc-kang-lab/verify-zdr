"""Arithmetic and input-domain regressions. These inputs are synthetic."""
from fractions import Fraction
import unittest
from unittest.mock import patch

import check

DIGEST = "a" * 64


def request():
    return {
        "format": check.FORMAT,
        "subject": {name: DIGEST for name in check.SUBJECT_FIELDS},
        "precision": 1000,
        "roster_mass": 6,
        "limits": {"time_unit": "fixture steps", "complete_tester_time": 100, "fuel": 7,
                   "evidence_sha256": DIGEST},
        "workers": [None, {"reach_upper": "1/1000", "evidence_sha256": DIGEST}],
        "primitives": {},
        "outer": {
            "real": {"width": 2, "depth": 2, "roots": [{"weight": 1, "reserve": 3}],
                     "evidence_sha256": DIGEST},
            "ideal": {"width": 3, "depth": 1, "roots": [{"weight": 2, "reserve": 3},
                                                        {"weight": 1, "reserve": 1}],
                      "evidence_sha256": DIGEST},
        },
        "target": "1/2",
    }


def with_primitive_claims(config, upper):
    config["primitives"] = {
        role: {"upper": upper, "scope_sha256": domain["scope_sha256"], "evidence_sha256": DIGEST,
               "through_time": config["limits"]["complete_tester_time"],
               "through_accesses": domain["challenge_accesses"]}
        for role, domain in check.subject_scope(config).items()
    }
    return config


class PricingTest(unittest.TestCase):
    def test_same_row_packet_weight_uses_the_original_roster_denominator(self):
        config = request()
        config["workers"] = [None]
        direct = check.evaluate(config, same_row_mass=2)
        self.assertEqual(direct["packet_upper"], "1/3")
        self.assertEqual((direct["fee_upper"], direct["fee_denominator"]), (2000, 6000))
        self.assertEqual(Fraction(direct["raw_gap_upper"]), Fraction(1, 3) + Fraction(1, 4) + Fraction(2, 9))
        with self.assertRaisesRegex(ValueError, "exceeds the original roster mass"):
            check.evaluate(config, same_row_mass=7)
        with self.assertRaisesRegex(ValueError, "singleton roster"):
            check.evaluate(request(), same_row_mass=2)

    def test_worker_reach_and_branch_composition(self):
        result = check.evaluate(with_primitive_claims(request(), "1/1000"))
        self.assertEqual(result["single_worker_primitive_upper"], "9/500")
        self.assertEqual([row["integer_cap"] for row in result["workers"]], [18, 1])
        self.assertEqual([row["basis"] for row in result["workers"]], ["primitive_price", "certified_reach"])
        self.assertEqual(result["fee_upper"], 114)
        self.assertEqual(result["fee_denominator"], 6000)
        self.assertEqual(result["outer"]["real"], {"total": 4, "retained": 3, "loss": "1/4"})
        self.assertEqual(result["outer"]["ideal"], {"total": 9, "retained": 7, "loss": "2/9"})
        self.assertEqual(Fraction(result["raw_gap_upper"]), Fraction(19, 1000) + Fraction(1, 4) + Fraction(2, 9))
        self.assertTrue(result["fits_target_conditionally"])
        self.assertEqual(check.digest(check.canonical(result)),
                         "7adb924af4b5dd244a46d97f4c3ed592f05357b4fd2583c7d0301e0945cc585b")

    def test_partial_charges_use_original_attached_roots(self):
        config = with_primitive_claims(request(), "1/1000")
        config["outer"]["real"]["roots"][0]["weight"] = 12
        for root in config["outer"]["ideal"]["roots"]:
            root["weight"] *= 2
        previous = check.evaluate(config)
        domains = check.subject_scope(config)
        config["partial_packet"] = {
            "real": {"uncovered_weight": 1, "total_weight": 12, "evidence_sha256": DIGEST},
            "ideal": {"uncovered_weight": 1, "evidence_sha256": DIGEST},
        }
        self.assertEqual(check.subject_scope(config), domains)
        result = check.evaluate(config)
        self.assertEqual(result["status"], previous["status"])
        self.assertEqual(result["outer"], previous["outer"])
        self.assertEqual(result["packet_upper"], previous["packet_upper"])
        self.assertEqual(result["fee_denominator"], previous["fee_denominator"])
        self.assertEqual(result["partial_packet"], {
            "real": {"basis": "certified_uncovered_weight", "uncovered_weight": 1, "total_weight": 12,
                     "charge": "1/12"},
            "ideal": {"basis": "certified_uncovered_weight", "uncovered_weight": 1, "total_weight": 6,
                      "charge": "1/6"},
        })
        partial = Fraction(1, 12) + Fraction(1, 6)
        self.assertEqual(Fraction(result["raw_gap_upper"]), Fraction(previous["raw_gap_upper"]) + partial)
        self.assertEqual(Fraction(result["headroom_after_outer_and_partial_losses"]),
                         Fraction(previous["headroom_after_outer_losses"]) - partial)
        self.assertEqual(result["partial_packet_proof_source_sha256"], check.partial_packet_sources())
        del config["partial_packet"]["real"]
        config["outer"]["real"]["roots"][0]["weight"] = 10
        self.assertEqual(check.evaluate(config)["partial_packet"]["real"], {
            "basis": "assumed_exact_correspondence", "uncovered_weight": 0, "total_weight": 10, "charge": "0",
        })

    def test_reject_partial_overmass_and_substituted_denominator(self):
        config = request()
        for root in config["outer"]["ideal"]["roots"]:
            root["weight"] *= 2
        claim = {"uncovered_weight": 7, "evidence_sha256": DIGEST}
        config["partial_packet"] = {"ideal": claim}
        with self.assertRaisesRegex(ValueError, "uncovered weight exceeds"):
            check.evaluate(config)
        claim["uncovered_weight"] = 1
        claim["total_weight"] = 9
        with self.assertRaisesRegex(ValueError, "total weight differs"):
            check.evaluate(config)

    def test_reject_partial_root_weight_that_is_not_a_roster_multiple(self):
        config = request()
        config["outer"]["real"]["roots"][0]["weight"] = 10
        config["partial_packet"] = {
            "real": {"uncovered_weight": 1, "total_weight": 10, "evidence_sha256": DIGEST},
        }
        with self.assertRaisesRegex(ValueError, "positive multiple of packet roster mass"):
            check.evaluate(config)

    def test_partial_proof_pins_only_apply_to_revised_requests(self):
        config = request()
        with patch.object(check, "PARTIAL_PACKET_REFERENCE_SET", DIGEST):
            check.evaluate(config)
            config["outer"]["real"]["roots"][0]["weight"] = 6
            config["partial_packet"] = {"real": {"uncovered_weight": 0, "evidence_sha256": DIGEST}}
            with self.assertRaisesRegex(ValueError, "partial packet correspondence proof inputs changed"):
                check.evaluate(config)

    def test_round_up_and_allow_incomplete_prices(self):
        result = check.evaluate(with_primitive_claims(request(), "1/2800"))
        self.assertEqual(result["workers"][0]["integer_cap"], 7)
        incomplete = with_primitive_claims(request(), "1/1000")
        del incomplete["primitives"]["first_public_salt_extract"]
        result = check.evaluate(incomplete)
        self.assertIsNone(result["single_worker_primitive_upper"])
        self.assertEqual(result["missing_primitive_slots"], ["first_public_salt_extract"])
        self.assertEqual(result["workers"][0]["integer_cap"], 1000)
        self.assertEqual(result["clipped_gap_upper"], "1")

    def test_scope_time_and_query_substitutions(self):
        config = with_primitive_claims(request(), "1/1000")
        config["subject"]["roster_sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "different primitive domain"):
            check.evaluate(config)

        config = with_primitive_claims(request(), "1/1000")
        config["primitives"]["first_ddh"]["through_time"] = 99
        with self.assertRaisesRegex(ValueError, "first_ddh through time"):
            check.evaluate(config)

        required = check.subject_scope(request())
        for role in ("request_full_block", "response_full_block"):
            self.assertEqual(required[role]["challenge_accesses"], 962)
            with self.subTest(role=role):
                config = with_primitive_claims(request(), "1/1000")
                config["primitives"][role]["through_accesses"] = 961
                with self.assertRaisesRegex(ValueError, role + " through accesses"):
                    check.evaluate(config)

        config = with_primitive_claims(request(), "1/1000")
        config["primitives"]["request_full_block"]["through_accesses"] = 258
        with self.assertRaisesRegex(ValueError, "request_full_block through accesses"):
            check.evaluate(config)

    def test_fresh_stop_needs_no_primitive_or_reach_claim(self):
        config = request()
        config["workers"][1] = None
        config["limits"]["fuel"] = 1
        result = check.evaluate(config)
        self.assertEqual([row["basis"] for row in result["workers"]], ["fresh_stop", "fresh_stop"])
        self.assertEqual(result["packet_upper"], "0")
        self.assertEqual(result["raw_gap_upper"], "17/36")

    def test_reject_invalid_branch_mass_and_float_price(self):
        config = request()
        config["outer"]["real"]["roots"][0]["reserve"] = 5
        with self.assertRaisesRegex(ValueError, "exceeds its full tape volume"):
            check.evaluate(config)
        config = with_primitive_claims(request(), 0.125)
        with self.assertRaisesRegex(ValueError, "expected an exact rational"):
            check.evaluate(config)


if __name__ == "__main__":
    unittest.main()
