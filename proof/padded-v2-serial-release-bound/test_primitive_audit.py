"""Check exact scope and signature binding for the nine priced primitive roles."""

from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock

HERE = Path(__file__).resolve().parent
AUDIT = runpy.run_path(str(HERE / "primitive_audit.py"))
SIGNED = runpy.run_path(str(HERE / "signed_input.py"))
PRICING = SimpleNamespace(**runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py")))


def pin(label):
    return PRICING.digest(label.encode())


class PrimitiveAuditTest(unittest.TestCase):
    def setUp(self):
        self.context = {
            "profile_sha256": pin("selected x86 serial profile"),
            "proof_mode": "optional_ticket",
            "proof_sha256": pin("original optional theorem"),
            "host_law_sha256": pin("selected original host law"),
            "host_tape_sha256": pin("selected positive original tape"),
            "policy_sha256": pin("selected host implementation"),
            "terminal_test_sha256": pin("selected original test"),
            "reviewer_key_sha256": pin("independently selected reviewer"),
        }
        self.config = {
            "format": PRICING.FORMAT,
            "subject": {"workload_sha256": pin("workload"), "roster_sha256": pin("roster"),
                        "tester_domain_sha256": pin("exact original tester")},
            "limits": {"time_unit": "modeled work", "complete_tester_time": 180, "fuel": 6,
                       "evidence_sha256": pin("cost evidence")},
            "precision": 1024,
            "roster_mass": 3,
            "workers": [None],
            "primitives": {},
            "outer": {},
            "target": "1/16",
        }
        domains = PRICING.subject_scope(self.config)
        self.config["primitives"] = {
            role: {"scope_sha256": domain["scope_sha256"], "upper": "1/1024",
                   "evidence_sha256": pin(role), "through_time": 180,
                   "through_accesses": domain["challenge_accesses"]}
            for role, domain in domains.items()
        }
        self.document = {"format": AUDIT["STATEMENT"], "context": deepcopy(self.context), "roles": {}}
        for role, claim in self.config["primitives"].items():
            self.document["roles"][role] = {
                "assumption": AUDIT["ASSUMPTIONS"][role], "tier": "reviewed_computational_assumption",
                "claim": deepcopy(claim),
            }

    def replay(self):
        return AUDIT["replay"](self.document, self.context, self.config, PRICING)

    def test_reports_exact_role_probability_and_original_required_budgets(self):
        report, files = self.replay()
        self.assertEqual(report["status"], "conditional_reviewed_primitive_claims")
        self.assertEqual(report["single_worker_primitive_upper"], "9/512")
        self.assertEqual(report["reviewer_key_sha256"], self.context["reviewer_key_sha256"])
        self.assertEqual(set(report["roles"]), set(PRICING.LEAVES))
        self.assertEqual(report["roles"]["request_full_block"]["required_accesses"], 962)
        self.assertEqual(report["roles"]["request_full_block"]["required_time"], 180)
        self.assertEqual(files["qualified_primitive.response_full_block.evidence"], pin("response_full_block"))
        self.assertNotEqual(report["roles"]["first_public_salt_extract"]["assumption"],
                            report["roles"]["first_expand_hmac"]["assumption"])

    def test_requires_explicit_public_salt_assumption(self):
        self.document["roles"]["first_public_salt_extract"]["assumption"] = AUDIT["ASSUMPTIONS"]["first_expand_hmac"]
        with self.assertRaisesRegex(ValueError, "first_public_salt_extract.*different primitive assumption"):
            self.replay()

    def test_uniform_reference_ddh_requires_both_sampler_endpoints_and_exact_encoding(self):
        record = self.document["roles"]["first_ddh"]
        record["reference_transfer"] = reference = {
            "law": AUDIT["UNIFORM_DDH_LAW"], "encoding": AUDIT["DDH_ENCODING"],
            "proof_sha256": AUDIT["TRANSFER_SHA256"], "upper": "1/1024",
            "through_time": 180, "through_accesses": 1, "uniform_bound_sha256": pin("uniform ceiling"),
            "endpoint_correspondence_sha256": pin("exact original encoded endpoints"),
        }
        claim = self.config["primitives"]["first_ddh"]
        missing = AUDIT["X25519_ORDER_OFFSET"]
        classes = (1 << 251) + (missing - 1) // 2
        pair = Fraction(2 * classes * missing - missing ** 2, classes ** 2)
        for candidate in (Fraction(1, 1024), Fraction(1, 1024) + pair):
            claim["upper"] = record["claim"]["upper"] = str(candidate)
            with self.assertRaisesRegex(ValueError, "omits the two-endpoint sampling transfer"):
                self.replay()
        sufficient = Fraction(1, 1024) + 2 * pair
        claim["upper"] = record["claim"]["upper"] = str(sufficient)
        report, files = self.replay()
        transfer = report["roles"]["first_ddh"]["reference_transfer"]
        self.assertEqual(transfer["weighted_endpoint_proof_sha256"],
                         PRICING.digest(AUDIT["WEIGHTED_TRANSFER"].read_bytes()))
        self.assertEqual(Fraction(transfer["pair_variation"]), pair)
        self.assertEqual(Fraction(transfer["required_clamped_upper"]), sufficient)
        self.assertEqual(files["qualified_primitive.first_ddh.endpoint_correspondence_sha256"],
                         reference["endpoint_correspondence_sha256"])
        self.assertNotIn("reference_transfer", report["roles"]["first_public_salt_extract"])
        for field, changed, error in (("law", "zero_inclusive", "nonzero sign-class law"),
                                      ("encoding", "plain_montgomery_coordinate", "X25519 encoding"),
                                      ("through_time", 179, "uniform DDH through time"),
                                      ("through_accesses", 0, "uniform DDH through accesses")):
            with self.subTest(field=field):
                record["reference_transfer"] = {**reference, field: changed}
                with self.assertRaisesRegex(ValueError, error):
                    self.replay()

    def test_signed_claim_must_equal_exact_submitted_pricing_claim(self):
        role = "first_ddh"
        original = self.config["primitives"][role]
        for field, changed in (
            ("upper", "2/1024"),
            ("evidence_sha256", pin("different DDH evidence")),
            ("through_time", 181),
            ("through_accesses", 2),
        ):
            with self.subTest(field=field):
                self.document["roles"][role]["claim"] = {**original, field: changed}
                with self.assertRaisesRegex(ValueError, "first_ddh.*exact submitted claim"):
                    self.replay()

    def test_matched_signature_domain_claim_still_needs_full_time_and_queries(self):
        role = "response_full_block"
        original = self.config["primitives"][role]
        for field, changed, error in (
            ("through_accesses", 961, "through accesses"),
            ("through_time", 179, "through time"),
            ("scope_sha256", pin("other role's scope"), "different primitive domain"),
        ):
            with self.subTest(field=field):
                claim = {**original, field: changed}
                self.config["primitives"][role] = self.document["roles"][role]["claim"] = claim
                with self.assertRaisesRegex(ValueError, error):
                    self.replay()

    def test_unpriced_role_and_extra_reviewed_role_are_not_qualified(self):
        evidence = self.config["primitives"].pop("first_ddh")
        self.document["roles"]["other_role"] = self.document["roles"]["first_ddh"]
        with self.assertRaisesRegex(ValueError, "all nine submitted pricing roles"):
            self.replay()
        self.config["primitives"]["first_ddh"] = evidence
        with self.assertRaisesRegex(ValueError, "reviewed primitive roles"):
            self.replay()

    def test_evidence_tier_cannot_create_a_better_bound(self):
        record = self.document["roles"]["first_ddh"]
        record["tier"] = "unauthenticated_measurement"
        with self.assertRaisesRegex(ValueError, "unknown evidence tier"):
            self.replay()
        record["tier"] = "trivial_upper_one"
        with self.assertRaisesRegex(ValueError, "trivial evidence tier requires upper one"):
            self.replay()
        record["claim"]["upper"] = self.config["primitives"]["first_ddh"]["upper"] = 1
        report, _ = self.replay()
        self.assertEqual(report["roles"]["first_ddh"]["upper"], "1")
        record["tier"] = "reviewed_concrete_bound"
        self.assertEqual(self.replay()[0]["roles"]["first_ddh"]["tier"], "reviewed_concrete_bound")

    def test_crossed_context_with_identical_roles_is_rejected(self):
        for field in ("host_tape_sha256", "profile_sha256", "proof_sha256", "terminal_test_sha256",
                      "reviewer_key_sha256"):
            with self.subTest(field=field):
                self.document["context"] = {**self.context, field: pin("crossed " + field)}
                with self.assertRaisesRegex(ValueError, "different original pricing context"):
                    self.replay()

    def test_rejects_a_different_reviewer_before_opening_signed_inputs(self):
        selection = {"format": AUDIT["FORMAT"], "statement_sha256": pin("statement"),
                     "signature_sha256": pin("signature"), "reviewer_key_sha256": pin("unselected reviewer")}
        read = Mock()
        with self.assertRaisesRegex(ValueError, "differs from the independently selected reviewer"):
            AUDIT["load"](selection, self.context, self.config, PRICING, read)
        read.assert_not_called()

    def test_real_signatures_bind_the_exact_statement_bytes(self):
        with tempfile.TemporaryDirectory(prefix="qualified-primitive-test-") as tmp:
            directory = Path(tmp)
            private = directory / "reviewer-private.pem"
            public = directory / "reviewer-public.pem"
            payload = directory / "review.json"
            signature = directory / "review.json.sig"
            subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                            "-out", private], check=True, capture_output=True)
            subprocess.run(["openssl", "pkey", "-in", private, "-pubout", "-out", public],
                           check=True, capture_output=True)
            public_bytes = public.read_bytes()
            reviewer = PRICING.digest(public_bytes)
            self.context["reviewer_key_sha256"] = reviewer
            self.document["context"] = deepcopy(self.context)
            raw = PRICING.canonical(self.document)
            payload.write_bytes(raw)
            subprocess.run(["openssl", "dgst", "-sha256", "-sign", private, "-out", signature, payload],
                           check=True, capture_output=True)
            signature_bytes = signature.read_bytes()
            files = {PRICING.digest(data): data for data in (raw, signature_bytes, public_bytes)}

            def read_pin(digest, maximum=65_536):
                data = files[digest]
                if len(data) > maximum or PRICING.digest(data) != digest:
                    raise ValueError("signed fixture differs from its selected pin")
                return data

            def verify(selection):
                return SIGNED["read"](selection, read_pin,
                    lambda value: json.loads(value, object_pairs_hook=PRICING.unique))

            selector = {"format": AUDIT["FORMAT"], "statement_sha256": PRICING.digest(raw),
                        "signature_sha256": PRICING.digest(signature_bytes), "reviewer_key_sha256": reviewer}
            report, roles = AUDIT["load"](selector, self.context, self.config, PRICING, verify)
            self.assertEqual(report["statement_sha256"], selector["statement_sha256"])
            self.assertEqual(roles["qualified_primitive.reviewer_key_sha256"], reviewer)
            new_bytes = b" " + raw
            crossed = PRICING.digest(new_bytes)
            files[crossed] = new_bytes
            bad = {**selector, "statement_sha256": crossed}
            with self.assertRaisesRegex(ValueError, "signature does not match pinned key"):
                AUDIT["load"](bad, self.context, self.config, PRICING, verify)


if __name__ == "__main__":
    unittest.main()
