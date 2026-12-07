from copy import deepcopy
from pathlib import Path
import runpy
import unittest

import representative_real_votes as votes


HERE = Path(__file__).resolve().parent
MODULE = runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py"))
PRICING = type("Pricing", (), {name: staticmethod(MODULE[name])
                  for name in ("canonical", "digest", "fields", "hash_pin", "natural", "probability", "unique")})
MIDDLE = runpy.run_path(str(HERE / "middle_votes.py"))


class RepresentativeRealVotes(unittest.TestCase):
    def put(self, raw):
        if type(raw) is str:
            raw = raw.encode()
        pin = PRICING.digest(raw)
        self.blobs[pin] = raw
        return pin

    def put_json(self, document):
        return self.put(PRICING.canonical(document))

    def setUp(self):
        self.blobs = {}
        self.first, self.second, self.zero = (self.put(f"original host tape {i}") for i in range(3))
        self.ref, self.target = (self.put(f"deterministic environment {i}") for i in range(2))
        self.evidence = self.put("protected original law/realization/stopped scoring justification")
        self.scope = {
            "reference_environment_sha256": self.ref, "environment_sha256": self.target,
            "reference_manifest_sha256": self.put("independently signed original reference manifest"),
            "conditional_host_law_sha256": self.put("original common ordered host law"),
            "terminal_test_sha256": self.put("selected original terminal test"),
            "original_private_randomness_sha256": self.put("original representative randomness"),
            "limit": 5,
        }
        self.ids = [self.put(f"original realization occurrence {i}") for i in range(4)]
        self.ref_laws = {tape: self.put(f"reviewed real law for {tape}") for tape in (self.first, self.second)}
        self.original = {
            "manifest_sha256": self.scope["reference_manifest_sha256"],
            "host_law_sha256": self.scope["conditional_host_law_sha256"],
            "installed_response_application": {"environment_sha256": self.ref,
                "terminal_test_sha256": self.scope["terminal_test_sha256"]},
            "original_host_tapes": [
                {"tape_sha256": tape, "weight": weight}
                for tape, weight in ((self.first, 2), (self.zero, 0), (self.second, 1), (self.first, 1))],
            "fixed_tape_certificates": {tape: {"reviewed_original_laws": {"real": {"review_sha256": law}}}
                                        for tape, law in self.ref_laws.items()},
        }
        self.real = {"format": votes.REAL, "context": self.scope.copy(), "tapes": {self.first: {
            "reference_real": self.arm(self.first, "reference_real", (2, 3, 5, 0), ((0, True), (1, False))),
            "target_real": self.arm(self.first, "target_real", (11, 2, 7, 0), ((0, True), (1, False))),
        }}}

    def arm(self, tape, name, weights, ballots):
        scope = {**self.scope, "host_tape_sha256": tape, "arm": name,
                 "arm_environment_sha256": self.ref if name == "reference_real" else self.target}
        law = (self.ref_laws[tape] if name == "reference_real" else
               self.put_json({"format": votes.TARGET_LAW, "context": scope, "evidence_sha256": self.evidence}))
        scope = {**scope, "law_sha256": law}
        roster = self.put_json({"format": votes.ROSTER, "context": scope, "rows": [
            {"occurrence_sha256": occurrence, "weight": weight} for occurrence, weight in zip(self.ids, weights)]})
        scope = {**scope, "roster_sha256": roster}
        realization = self.put_json({"format": votes.REALIZATION, "context": scope, "evidence_sha256": self.evidence})
        scope = {**scope, "realization_sha256": realization}
        proof_rows = [
            {"occurrence_sha256": self.ids[i], "scored_proof_sha256": self.put_json({
                "format": MIDDLE["SCORED_PROOF"], "context": scope, "arm": name,
                "occurrence_sha256": self.ids[i], "ballot": vote, "evidence_sha256": self.evidence,
            })}
            for i, vote in ballots
        ]
        return {"law_sha256": law, "roster_sha256": roster, "realization_sha256": realization, "ballots": proof_rows}

    def replay(self):
        return votes.audit(self.real, self.scope, self.original, pricing=PRICING, read=self.blobs.__getitem__)

    def test_sparse_real_ballots_keep_both_original_denominators_and_duplicate_host_tapes(self):
        report = self.replay()
        self.assertEqual(report["original_host_tape_mass"], 4)
        first = report["by_host_tape"][self.first]
        self.assertEqual((first["original_host_weight"], first["by_arm"]["reference_real"]["original_weight"],
                          first["by_arm"]["target_real"]["original_weight"]), (3, 10, 20))
        self.assertEqual(first["target_real_minus_reference_real"], votes.endpoints("-3/20", "7/10"))
        self.assertEqual(report["by_host_tape"][self.second], {
            "original_host_weight": 1, "basis": "unqualified_real_vote_tape",
            "by_arm": {arm: votes.endpoints(0, 1) for arm in votes.ARMS},
            "target_real_minus_reference_real": votes.endpoints(-1, 1),
        })
        self.assertEqual(report["by_arm"], {"reference_real": votes.endpoints("3/20", "31/40"),
                                            "target_real": votes.endpoints("33/80", "37/40")})
        self.assertEqual(report["target_real_minus_reference_real"], votes.endpoints("-29/80", "31/40"))
        self.assertEqual(report["reference_real_minus_target_real"], votes.endpoints("-31/40", "29/80"))
        self.assertEqual(report["symmetric_gap_upper"], "31/40")

    def test_opposite_exact_tape_directions_are_preserved(self):
        for tape, ref, target in ((self.first, False, True), (self.second, True, False)):
            self.real["tapes"][tape] = {
                "reference_real": self.arm(tape, "reference_real", (14,), ((0, ref),)),
                "target_real": self.arm(tape, "target_real", (29,), ((0, target),)),
            }
        report = self.replay()
        self.assertEqual(report["target_real_minus_reference_real"], votes.endpoints("1/2", "1/2"))
        self.assertEqual(report["symmetric_gap_upper"], "1/2")

    def test_reference_pin_must_come_from_checked_original_host_tape(self):
        self.real["tapes"][self.first]["reference_real"]["law_sha256"] = self.ref_laws[self.second]
        with self.assertRaisesRegex(ValueError, "change the reviewed reference real law"):
            self.replay()

    def test_optional_reviewed_full_host_cap_requires_scope_fields_and_exact_evidence(self):
        self.assertNotIn("reviewed_real_gap_upper", self.replay())
        self.real["real_arm_gap_upper"] = "1/4"
        with self.assertRaisesRegex(ValueError, "wrong fields for real-arm vote transfer"):
            self.replay()
        self.real["real_arm_evidence_sha256"] = self.evidence
        report = self.replay()
        self.assertEqual(report["reviewed_real_gap_upper"], "1/4")
        self.assertEqual(report["target_real_minus_reference_real"], votes.endpoints("-29/80", "31/40"))
        self.real["real_arm_gap_upper"] = 0.25
        with self.assertRaisesRegex(ValueError, "exact rational"):
            self.replay()

    def test_target_realization_roster_and_law_cannot_cross_scope(self):
        current = self.real["tapes"][self.first]["target_real"]
        foreign = self.arm(self.second, "target_real", (7,), ((0, True),))
        for field, label in (("law_sha256", "target deployed-real law"), ("roster_sha256", "deployed-real roster"),
                             ("realization_sha256", "deployed-real realization")):
            crossed = {**current, field: foreign[field]}
            self.real["tapes"][self.first]["target_real"] = crossed
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"{label} changes"):
                self.replay()

    def test_scored_proof_cannot_move_between_arms_or_occurrences(self):
        target = self.real["tapes"][self.first]["target_real"]
        label, second = target["ballots"]
        ref = self.real["tapes"][self.first]["reference_real"]["ballots"][0]
        for choice, error in (([ref], "changes the original arm or occurrence"),
                              ([{**label, "scored_proof_sha256": second["scored_proof_sha256"]}],
                               "changes the original arm or occurrence"),
                              ([label, label], "duplicate identity")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                target["ballots"] = choice
                self.replay()

    def test_reject_changed_target_environment_and_unrelated_tape(self):
        self.real["context"]["environment_sha256"] = self.put("crossed target")
        with self.assertRaisesRegex(ValueError, "real-arm vote transfer changes"):
            self.replay()
        self.real["context"] = deepcopy(self.scope)
        self.real["tapes"][self.zero] = None
        with self.assertRaisesRegex(ValueError, "original positive host support"):
            self.replay()

    def test_tampered_protected_artifacts_fail_even_if_named_by_selected_pin(self):
        target = self.real["tapes"][self.first]["target_real"]
        self.blobs[target["realization_sha256"]] = b"altered"
        with self.assertRaisesRegex(ValueError, "selected SHA-256"):
            self.replay()


if __name__ == "__main__":
    unittest.main()
