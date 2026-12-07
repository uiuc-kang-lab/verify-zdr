"""Check attachment and request substitution with synthetic evidence."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check


class PricingEvidenceTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.evidence = self.work / "evidence"
        self.evidence.mkdir()
        self.request = self.work / "request.json"
        self.pricing = check.pricing_module()
        self.config = {
            "format": self.pricing.FORMAT,
            "subject": {field: self.put(field) for field in self.pricing.SUBJECT_FIELDS},
            "limits": {"time_unit": "fixture steps", "fuel": 2, "complete_tester_time": 100,
                       "evidence_sha256": self.put("tester limits")},
            "precision": 1000,
            "roster_mass": 6,
            "workers": [None, {"reach_upper": "1/1000", "evidence_sha256": self.put("reach")}],
            "primitives": {},
            "outer": {
                "real": {"width": 2, "depth": 2, "roots": [{"weight": 1, "reserve": 3}],
                         "evidence_sha256": self.put("real branch and marginal")},
                "ideal": {"width": 3, "depth": 1, "roots": [{"weight": 2, "reserve": 3},
                                                           {"weight": 1, "reserve": 1}],
                          "evidence_sha256": self.put("ideal branch and marginal")},
            },
            "target": "1/2",
        }
        shared_primitive = self.put("synthetic claims for all primitive roles")
        for role, domain in self.pricing.subject_scope(self.config).items():
            self.config["primitives"][role] = {
                "upper": "1/1000", "scope_sha256": domain["scope_sha256"],
                "evidence_sha256": shared_primitive, "through_time": 100,
                "through_accesses": domain["challenge_accesses"],
            }
        self.request.write_bytes(self.pricing.canonical(self.config))
        self.pin = self.pricing.digest(self.request.read_bytes())

    def put(self, description):
        raw = f"synthetic {description}\n".encode()
        pin = self.pricing.digest(raw)
        (self.evidence / pin).write_bytes(raw)
        return pin

    def test_all_role_bindings_and_conditional_bound(self):
        result = check.replay(self.request, self.pin, self.evidence)
        self.assertEqual(result["request_sha256"], self.pin)
        self.assertEqual(result["status"], "verified_input_bytes_and_conditional_arithmetic")
        self.assertEqual(result["release_status"], "requires_independent_qualification")
        self.assertEqual(result["conditional_arithmetic"]["raw_gap_upper"], "4421/9000")
        self.assertTrue(result["conditional_arithmetic"]["fits_target_conditionally"])
        self.assertEqual(len(result["evidence"]), 16)
        for name, record in result["evidence"].items():
            self.assertEqual(record["bytes"], len((self.evidence / record["sha256"]).read_bytes()), name)

    def test_substitution_rejected_before_calculation(self):
        for pin, message in (
            (self.config["workers"][1]["evidence_sha256"], "worker.1.reach"),
            (self.config["primitives"]["first_ddh"]["evidence_sha256"], "primitive.first_ddh"),
            (self.config["outer"]["ideal"]["evidence_sha256"], "outer.ideal.branch_and_marginal"),
        ):
            with self.subTest(role=message):
                path = self.evidence / pin
                original = path.read_bytes()
                path.write_bytes(b"substituted contents")
                self.addCleanup(path.write_bytes, original)
                with patch.object(check, "pricing_module", return_value=self.pricing), patch.object(self.pricing, "evaluate") as evaluate:
                    with self.assertRaisesRegex(ValueError, message):
                        check.replay(self.request, self.pin, self.evidence)
                    evaluate.assert_not_called()
                path.write_bytes(original)

    def test_changed_request_rejected_even_when_evidence_matches(self):
        self.config["workers"][1]["reach_upper"] = "0"
        self.request.write_bytes(self.pricing.canonical(self.config))
        with self.assertRaisesRegex(ValueError, "independently selected SHA-256"):
            check.replay(self.request, self.pin, self.evidence)

    def test_pinned_partial_packet_attachment(self):
        proof = self.put("real complete attached roster and uncovered mass")
        self.config["outer"]["real"]["roots"][0]["weight"] = 6
        self.config["partial_packet"] = {
            "real": {"uncovered_weight": 6, "evidence_sha256": proof},
        }
        raw = self.pricing.canonical(self.config)
        self.request.write_bytes(raw)
        pin = self.pricing.digest(raw)
        result = check.replay(self.request, pin, self.evidence)
        role = "partial_packet.real.uncovered_weight"
        self.assertEqual(result["evidence"][role]["sha256"], proof)
        self.assertEqual(result["conditional_arithmetic"]["partial_packet"]["real"]["charge"], "1")
        self.assertEqual(result["conditional_arithmetic"]["raw_gap_upper"], "13421/9000")
        self.assertEqual(result["conditional_arithmetic"]["clipped_gap_upper"], "1")
        self.assertEqual(result["release_status"], "requires_independent_qualification")

        attachment = self.evidence / proof
        with patch.object(check, "pricing_module", return_value=self.pricing), patch.object(self.pricing, "evaluate") as evaluate:
            attachment.unlink()
            with self.assertRaises(FileNotFoundError):
                check.replay(self.request, pin, self.evidence)
            attachment.write_bytes(b"substituted contents")
            with self.assertRaisesRegex(ValueError, role):
                check.replay(self.request, pin, self.evidence)
            evaluate.assert_not_called()

    def test_missing_or_indirect_attachment_refused(self):
        pin = self.config["limits"]["evidence_sha256"]
        record = self.evidence / pin
        displaced = self.work / "displaced"
        record.rename(displaced)
        with self.assertRaises(FileNotFoundError):
            check.replay(self.request, self.pin, self.evidence)
        record.symlink_to(displaced)
        with self.assertRaises(OSError):
            check.replay(self.request, self.pin, self.evidence)


if __name__ == "__main__":
    unittest.main()
