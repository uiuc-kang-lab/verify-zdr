"""Exercise representative reuse through the signed release CLI and exact arithmetic."""

from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import unittest

import check
import representative_environment as representative
import representative_real_votes as real_votes
import representative_source as source
import test_check as original_fixture


HERE = Path(__file__).resolve().parent
MIXTURE = runpy.run_path(str(HERE / "environment_mixture.py"))
CALCULATOR = runpy.run_path(str(HERE.parent / "padded-v2-private-environment-pricing/compute.py"))


class RepresentativeEnvironment(unittest.TestCase):
    def test_signed_representative_cli_replays_original_reference(self):
        class Fixture(original_fixture.ReleaseBound):
            def check_signed_environment_mixture(self, signed, baseline, attachment, host_weighted):
                self.representative_fixture(signed, baseline, attachment, host_weighted)

            def representative_fixture(self, signed, baseline, attachment, host_weighted):
                def put_json(value):
                    return self.put(check.PRICING.canonical(value))

                manifest = put_json(self.config)
                self.assertEqual(manifest, baseline["manifest_sha256"])
                target_tape = self.put(b"fixed original private target component tape")
                environment_program = self.put(b"fixed original adaptive environment program")
                target = self.put(b"target deterministic environment")
                law = put_json({"format": MIXTURE["LAW"], "environment_program_sha256": environment_program,
                                "tapes": [{"private_tape_sha256": target_tape, "weight": 2},
                                          {"private_tape_sha256": target_tape, "weight": 3}]})
                self.put((check.PROFILE / "evidence.json").read_bytes())
                shared = {
                    "environment_program_sha256": environment_program,
                    "host_strategy_sha256": self.config["host_policy_sha256"],
                    "profile_sha256": baseline["profile_sha256"],
                    "installation_sha256": host_weighted["installation_sha256"],
                    "private_tape_law_sha256": law,
                }
                randomness = self.put(b"original shared environment coins and conditioning")
                limit = host_weighted["limit"]
                context = {**shared, "private_tape_sha256": target_tape, "environment_sha256": target,
                           "original_private_randomness_sha256": randomness, "limit": limit,
                           "reference_environment_sha256": host_weighted["environment_sha256"],
                           "reference_manifest_sha256": manifest,
                           "reference_installed_response_sha256": attachment,
                           "conditional_host_law_sha256": baseline["host_law_sha256"],
                           "terminal_test_sha256": host_weighted["terminal_test_sha256"]}
                original_law = host_weighted["per_tape"][self.first]["original_law_sha256"]
                common_trials = self.put(b"original joint worker setup seed and schedule identity")
                joint = put_json({
                    "format": representative.TRIALS, "context": context,
                    "tapes": {self.first: {"original_law_sha256": original_law,
                                           "joint_trial_identity_sha256": common_trials},
                              self.second: None},
                })
                scope = {**context, "common_joint_trials_sha256": joint}
                tape_scope = {**scope, "host_tape_sha256": self.first, "original_law_sha256": original_law,
                              "joint_trial_identity_sha256": common_trials}
                roster = json.loads((self.directory / original_law).read_bytes())["environments"][0]["rows"]
                labels = []
                for row in roster[2:]:
                    occurrence = row["occurrence_sha256"]
                    evidence = put_json({
                        "format": representative.CALLBACK, "context": {**tape_scope, "occurrence_sha256": occurrence},
                        "reached_simulator_callbacks_sha256": self.put(b"reached complete simulator callback queries"),
                        "reference_target_callback_agreement_sha256": self.put(b"same deterministic callback answers"),
                    })
                    labels.append({"occurrence_sha256": occurrence, "equivalence_sha256": evidence})
                real = put_json({"format": representative.REAL, "context": scope, "real_arm_gap_upper": "1/20",
                                 "real_arm_evidence_sha256": self.put(b"qualified deployed real arm transfer")})
                inner = {"format": representative.STATEMENT, "context": context,
                         "common_joint_trials_sha256": joint, "callback_equivalences": {self.first: labels},
                         "real_arm_transfer_sha256": real,
                         **{name: self.put(name.encode()) for name in representative.EVIDENCE}}
                outer = {"format": MIXTURE["STATEMENT"], **shared, "limit": limit, "target": "9/10",
                         "original_private_randomness_sha256": randomness,
                         "components": {target_tape: {"environment_sha256": target, "qualification_sha256": None}}}

                def selection(statement, *, signature_valid=True, outer_statement=outer):
                    endorsement = signed(representative.SELECTION, statement)
                    if not signature_valid:
                        descriptor = json.loads((self.directory / endorsement).read_bytes())
                        descriptor["statement_sha256"] = put_json({**statement, "callback_equivalences": {}})
                        endorsement = put_json(descriptor)
                    body = deepcopy(outer_statement)
                    body["components"][target_tape]["qualification_sha256"] = endorsement
                    return signed(MIXTURE["SELECTION"], body), endorsement

                selected, endorsement = selection(inner)
                output = self.directory / "qualified-representative-result.json"
                process = subprocess.run(
                    [sys.executable, "-B", str(HERE / "environment_mixture.py"),
                     "--evidence-directory", str(self.directory), "--expected-selection-sha256", selected,
                     "--output", str(output)], capture_output=True, text=True)
                self.assertEqual(process.returncode, 0, process.stderr)
                self.assertEqual(process.stdout, "")
                self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o600)
                report = json.loads(output.read_bytes())
                self.assertEqual(report["representative_environment_proof_sha256"], self.sha(MIXTURE["REACHED"]))
                self.assertEqual(report["original_private_tape_mass"], 5)
                self.assertEqual(report["per_private_tape"][target_tape]["environment_sha256"], target)
                self.assertEqual(report["per_private_tape"][target_tape]["basis"],
                                 "reviewer_qualified_reached_environment_transfer")
                replay = report["component_inputs"][target_tape]
                self.assertEqual(replay["qualification_sha256"], endorsement)
                self.assertEqual(replay["reference_environment_sha256"], host_weighted["environment_sha256"])
                self.assertEqual(replay["reference_real_minus_installed"], {"lower": "-13/16", "upper": "13/16"})
                self.assertEqual(replay["unresolved_simulator_gap_upper"], "29/80")
                self.assertEqual(replay["real_arm_gap_upper"], "1/20")
                self.assertEqual(replay["by_host_tape"][self.first]["original_trial_weight"], 20)
                self.assertEqual(replay["by_host_tape"][self.first]["qualified_trial_weight"], 17)
                self.assertEqual(replay["by_host_tape"][self.first]["callback_equivalences"],
                                 {row["occurrence_sha256"]: row["equivalence_sha256"] for row in labels})
                self.assertEqual(report["private_weighted_real_minus_installed"], {"lower": "-1", "upper": "1"})

                crossed = {**inner, "context": {**context, "private_tape_sha256": target}}
                with self.assertRaisesRegex(ValueError, "changes the original owner, tape or installation"):
                    MIXTURE["replay"](self.directory, selection(crossed)[0])
                with self.assertRaisesRegex(ValueError, "signature does not match pinned key"):
                    MIXTURE["replay"](self.directory, selection(inner, signature_valid=False)[0])

                swapped_callback = deepcopy(inner)
                swapped_callback["callback_equivalences"][self.first][0]["equivalence_sha256"] = labels[1]["equivalence_sha256"]
                with self.assertRaisesRegex(ValueError, "changes the original pair, tape or occurrence"):
                    MIXTURE["replay"](self.directory, selection(swapped_callback)[0])

                descriptor = self.config["host_policy_sha256"]
                program = json.loads((self.directory / descriptor).read_bytes())["policy_sha256"]
                self.assertNotEqual(program, descriptor)
                program_context = {**context, "host_strategy_sha256": program}
                program_trials = json.loads((self.directory / joint).read_bytes())
                program_trials["context"] = program_context
                program_joint = put_json(program_trials)
                program_tape_scope = {**tape_scope, "host_strategy_sha256": program,
                                      "common_joint_trials_sha256": program_joint}
                program_labels = []
                for original_label in labels:
                    proof = json.loads((self.directory / original_label["equivalence_sha256"]).read_bytes())
                    proof["context"] = {**program_tape_scope, "occurrence_sha256": original_label["occurrence_sha256"]}
                    program_labels.append({**original_label, "equivalence_sha256": put_json(proof)})
                program_real = json.loads((self.directory / real).read_bytes())
                program_real["context"] = {**program_context, "common_joint_trials_sha256": program_joint}
                program_inner = {**inner, "context": program_context, "common_joint_trials_sha256": program_joint,
                                 "callback_equivalences": {self.first: program_labels},
                                 "real_arm_transfer_sha256": put_json(program_real)}
                program_outer = {**outer, "format": MIXTURE["STATEMENT_WITH_HOST_PROGRAM"], "host_strategy_sha256": program}
                program_pin, _ = selection(program_inner, outer_statement=program_outer)
                executable_result = MIXTURE["replay"](self.directory, program_pin)
                self.assertNotIn("host_strategy_basis", report)
                self.assertEqual(executable_result["host_strategy_basis"], "original_adaptive_policy_program")
                self.assertEqual(executable_result["host_strategy_sha256"], program)
                self.assertEqual(executable_result["per_private_tape"], report["per_private_tape"])
                self.assertEqual(executable_result["component_inputs"][target_tape]["common_joint_trials_sha256"], program_joint)

                self.representative_real_votes_fixture(put_json, baseline, scope, inner, selection, target_tape, report)
                self.representative_source_fixture(put_json, scope, tape_scope, inner, selection,
                                                   target_tape, roster, host_weighted)

            def representative_real_votes_fixture(self, put_json, baseline, scope, inner, selection, target_tape, v1):
                scored = runpy.run_path(str(HERE / "middle_votes.py"))["SCORED_PROOF"]
                evidence = self.put(b"fixture original deployed-real law, roster and stopped scoring witnesses")
                occurrence_ids = [self.put(f"fixture deployed-real occurrence {i}".encode()) for i in range(3)]
                reference_law = (
                    baseline["fixed_tape_certificates"][self.first]["reviewed_original_laws"]["real"]["review_sha256"])

                def make_arm(name, law, weights_and_votes):
                    environment = scope["reference_environment_sha256" if name == "reference_real" else "environment_sha256"]
                    arm_scope = {**scope, "host_tape_sha256": self.first, "arm": name,
                                 "arm_environment_sha256": environment}
                    if law is None:
                        law = put_json({"format": real_votes.TARGET_LAW, "context": arm_scope, "evidence_sha256": evidence})
                    rows = [{"occurrence_sha256": occurrence, "weight": weight}
                            for occurrence, (weight, _) in zip(
                                occurrence_ids[:len(weights_and_votes)], weights_and_votes, strict=True)]
                    roster_scope = {**arm_scope, "law_sha256": law}
                    roster = put_json({"format": real_votes.ROSTER, "context": roster_scope, "rows": rows})
                    realization_scope = {**roster_scope, "roster_sha256": roster}
                    realization = put_json({"format": real_votes.REALIZATION, "context": realization_scope,
                                            "evidence_sha256": evidence})
                    proof_context = {**realization_scope, "realization_sha256": realization}
                    ballots = []
                    for row, (_, vote) in zip(rows, weights_and_votes, strict=True):
                        occurrence = row["occurrence_sha256"]
                        proof = put_json({
                            "format": scored, "context": proof_context,
                            "arm": name, "occurrence_sha256": occurrence, "ballot": vote, "evidence_sha256": evidence,
                        })
                        ballots.append({"occurrence_sha256": occurrence, "scored_proof_sha256": proof})
                    return {"law_sha256": law, "roster_sha256": roster, "realization_sha256": realization, "ballots": ballots}

                reference = make_arm("reference_real", reference_law, ((13, False),))
                target = make_arm("target_real", None, ((7, True), (7, False), (0, True)))
                real = {
                    "format": real_votes.REAL, "context": scope, "real_arm_gap_upper": "1/5",
                    "real_arm_evidence_sha256": self.put(b"fixture whole original host-law real gap cap"),
                    "tapes": {self.first: {"reference_real": reference, "target_real": target}, self.second: None},
                }

                def select(document):
                    return selection({**inner, "real_arm_transfer_sha256": put_json(document)})[0]

                selected = select(real)
                output = self.directory / "qualified-representative-real-votes.json"
                command = [sys.executable, "-B", str(HERE / "environment_mixture.py"),
                           "--evidence-directory", str(self.directory), "--expected-selection-sha256", selected,
                           "--output", str(output)]
                process = subprocess.run(command, capture_output=True, text=True)
                self.assertEqual(process.returncode, 0, process.stderr)
                self.assertEqual(process.stdout, "")
                report = json.loads(output.read_bytes())
                self.assertEqual(report["representative_real_vote_proof_sha256"], self.sha(MIXTURE["REAL_TRANSFER"]))
                self.assertEqual(v1["original_private_weighted_gap_upper"], "1")
                self.assertEqual(report["original_private_weighted_gap_upper"], "5/8")
                self.assertEqual(report["private_weighted_real_minus_installed"], {"lower": "-11/20", "upper": "5/8"})
                provenance = report["component_inputs"][target_tape]
                self.assertEqual(provenance["real_arm_gap_upper"], "1/5")
                self.assertEqual(provenance["directed_vote_composition"]["by_host_tape"][self.first],
                                 {"lower": "-2/5", "upper": "1/2"})
                audit = provenance["deployed_real_vote_audit"]
                self.assertEqual(audit["reviewed_real_gap_upper"], "1/5")
                self.assertEqual(audit["target_real_minus_reference_real"], {"lower": "1/8", "upper": "5/8"})
                first = audit["by_host_tape"][self.first]
                self.assertEqual(first["target_real_minus_reference_real"], {"lower": "1/2", "upper": "1/2"})
                self.assertEqual(first["by_arm"]["reference_real"]["law_sha256"], reference_law)
                self.assertEqual(first["by_arm"]["target_real"]["law_sha256"], target["law_sha256"])
                self.assertEqual(first["by_arm"]["reference_real"]["original_weight"], 13)
                self.assertEqual(first["by_arm"]["target_real"]["original_weight"], 14)
                self.assertEqual(audit["by_host_tape"][self.second]["basis"], "unqualified_real_vote_tape")

                with self.assertRaisesRegex(ValueError, "observations contradict the selected bounds"):
                    MIXTURE["replay"](self.directory, select({**real, "real_arm_gap_upper": "1/10"}))

                crossed = deepcopy(real)
                foreign_law = json.loads((self.directory / target["law_sha256"]).read_bytes())
                foreign_law["context"]["arm_environment_sha256"] = scope["reference_environment_sha256"]
                crossed["tapes"][self.first]["target_real"]["law_sha256"] = put_json(foreign_law)
                with self.assertRaisesRegex(ValueError, "target deployed-real law changes the original representative scope"):
                    MIXTURE["replay"](self.directory, select(crossed))

                crossed = deepcopy(real)
                crossed["tapes"][self.first]["target_real"]["realization_sha256"] = reference["realization_sha256"]
                with self.assertRaisesRegex(ValueError, "deployed-real realization changes the original representative scope"):
                    MIXTURE["replay"](self.directory, select(crossed))

            def representative_source_fixture(self, put_json, scope, tape_scope, inner, selection,
                                              target_tape, roster, host_weighted):
                law = self.put(b"fixture original target/reference source joint occurrence law")
                source_scope = {**tape_scope, "source_joint_law_sha256": law,
                                "qualification_sha256": host_weighted["per_tape"][self.first]["qualification_sha256"]}
                deployed = put_json({
                    "format": source.DEPLOYMENT, "context": source_scope, "lower": "-1/10", "upper": "0",
                    "target_real_law_sha256": self.put(b"fixture original target deployed real law"),
                    "target_alternate_law_sha256": self.put(b"fixture original target alternate packet law"),
                    "stopped_comparison_evidence_sha256": self.put(b"fixture original signed stopped comparison"),
                })
                qualified = roster[2]["occurrence_sha256"]
                different = roster[1]["occurrence_sha256"]

                def callback(occurrence):
                    return put_json({
                        "format": source.CALLBACK, "context": {**source_scope, "occurrence_sha256": occurrence},
                        "reached_source_callbacks_sha256": self.put(b"fixture reached original source callback stream"),
                        "source_callback_agreement_sha256": self.put(b"fixture original source answers agree"),
                    })

                same_callback = callback(qualified)

                def select(labels, *, include_real=False):
                    comparison = put_json({
                        "format": source.FORMAT, "context": scope, "tapes": {
                            self.first: {"source_joint_law_sha256": law, "deployed_real_comparison_sha256": deployed,
                                         "source_callbacks": labels},
                            self.second: None,
                        },
                    })
                    statement = {**inner, "format": representative.STATEMENT_WITH_SOURCE,
                                 "target_source_comparison_sha256": comparison}
                    if not include_real:
                        del statement["real_arm_transfer_sha256"]
                    return selection(statement)[0], comparison

                selected, comparison = select({qualified: same_callback})
                output = self.directory / "qualified-representative-target-source.json"
                command = [sys.executable, "-B", str(HERE / "environment_mixture.py"),
                           "--evidence-directory", str(self.directory), "--expected-selection-sha256", selected,
                           "--output", str(output)]
                process = subprocess.run(command, capture_output=True, text=True)
                self.assertEqual(process.returncode, 0, process.stderr)
                self.assertEqual(process.stdout, "")
                report = json.loads(output.read_bytes())
                self.assertEqual(report["original_private_weighted_gap_upper"], "7/16")
                self.assertEqual(report["private_weighted_real_minus_installed"], {"lower": "-7/16", "upper": "29/80"})
                self.assertEqual(report["representative_source_transfer_proof_sha256"],
                                 self.sha(check.PROOF / "padded-v2-source-environment-transfer/evidence.json"))
                self.assertEqual(report["per_private_tape"][target_tape]["basis"],
                                 "reviewer_qualified_target_source_comparison")
                checked = report["component_inputs"][target_tape]["target_source_comparison"]
                self.assertEqual(checked["comparison_sha256"], comparison)
                self.assertEqual(checked["by_host_tape"][self.first], {
                    "original_weight": 20, "jointly_credited_weight": 17, "source_simulator_gap_upper": "3/20",
                    "real_minus_alternate": {"lower": "-1/10", "upper": "0"},
                    "interval": {"lower": "-1/4", "upper": "3/20"}, "source_joint_law_sha256": law,
                    "deployed_real_comparison_sha256": deployed,
                })
                self.assertEqual(checked["by_host_tape"][self.second], {
                    "basis": "unqualified_tape", "interval": {"lower": "-1", "upper": "1"},
                })

                combined, _ = select({qualified: same_callback}, include_real=True)
                dual_report = MIXTURE["replay"](self.directory, combined)
                dual = dual_report["component_inputs"][target_tape]
                self.assertEqual(dual["real_arm_transfer_sha256"], inner["real_arm_transfer_sha256"])
                self.assertEqual(dual["real_arm_gap_upper"], "1/20")
                self.assertEqual(dual["target_source_comparison"], checked)
                self.assertEqual(dual_report["private_weighted_real_minus_installed"],
                                 report["private_weighted_real_minus_installed"])

                disjoint, _ = select({different: callback(different)})
                no_credit = MIXTURE["replay"](self.directory, disjoint)
                no_match = no_credit["component_inputs"][target_tape]["target_source_comparison"]
                self.assertEqual(no_match["by_host_tape"][self.first]["jointly_credited_weight"], 0)
                self.assertEqual(no_credit["original_private_weighted_gap_upper"], "1")
                crossed, _ = select({different: same_callback})
                with self.assertRaisesRegex(ValueError, "changes the selected environment, original law or occurrence"):
                    MIXTURE["replay"](self.directory, crossed)

        fixture = Fixture()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.check_signed_release_review(with_audited_exterior=True, with_environment_mixture=True)

    def test_exact_directional_transfer_uses_full_original_masses(self):
        stored = {}

        def put_bytes(raw):
            pin = check.PRICING.digest(raw)
            stored[pin] = raw
            return pin

        def put(value):
            return put_bytes(check.PRICING.canonical(value))

        def read(pin):
            try:
                return stored[pin]
            except KeyError:
                raise ValueError("unknown evidence pin") from None

        def document(pin):
            return json.loads(read(pin))

        reviewer, target, reference, tape, original, host_law, test, attachment, install, occurrence, omitted = (
            put_bytes(str(i).encode()) for i in range(11))
        host = put_bytes(b"selected original deterministic host")
        manifest = put({"host_policy_sha256": host})
        target_context = {"environment_sha256": target, "installation_sha256": install, "limit": None,
                          "host_strategy_sha256": host, "private_tape_sha256": tape}
        context = {**target_context, "reference_environment_sha256": reference,
                   "reference_manifest_sha256": manifest, "reference_installed_response_sha256": attachment,
                   "conditional_host_law_sha256": host_law, "terminal_test_sha256": test}
        law_identity = put_bytes(b"qualified original common conditional law")
        joint = put({"format": representative.TRIALS, "context": context,
                     "tapes": {tape: {"original_law_sha256": original, "joint_trial_identity_sha256": law_identity}}})
        scope = {**context, "common_joint_trials_sha256": joint}
        real_document = {"format": representative.REAL, "context": scope, "real_arm_gap_upper": "1/20",
                         "real_arm_evidence_sha256": put_bytes(b"qualified original real arms")}
        real = put(real_document)
        callback = put({"format": representative.CALLBACK,
                        "context": {**scope, "host_tape_sha256": tape, "original_law_sha256": original,
                                    "joint_trial_identity_sha256": law_identity, "occurrence_sha256": occurrence},
                        "reached_simulator_callbacks_sha256": put_bytes(b"qualified original reference queries"),
                        "reference_target_callback_agreement_sha256": put_bytes(b"matching actual responses and votes")})
        statement = {"format": representative.STATEMENT, "context": context, "common_joint_trials_sha256": joint,
                     "callback_equivalences": {tape: [{"occurrence_sha256": occurrence, "equivalence_sha256": callback}]},
                     "real_arm_transfer_sha256": real,
                     **{name: put_bytes(name.encode()) for name in representative.EVIDENCE}}
        checked = {"scope": CALCULATOR["CHECKED_SCOPE"], "status": CALCULATOR["CHECKED_STATUS"],
                   "installation_sha256": install, "limit": None, "environment_sha256": reference,
                   "terminal_test_sha256": test, "selection_sha256": attachment,
                   "original_weighted_gap_upper": "2/5",
                   "original_weighted_real_minus_installed": {"lower": "1/5", "upper": "2/5"},
                   "per_tape": {tape: {"original_law_sha256": original}}}

        def transfer(body):
            descriptor = {"format": representative.SELECTION, "observer_key_sha256": reviewer,
                          "statement_sha256": put(body), "signature_sha256": put_bytes(b"signature test stub")}
            return representative.transfer(
                descriptor, target_context, reviewer, pricing=check.PRICING, read=read, document=document,
                read_signed=lambda d: document(d["statement_sha256"]),
                reference=lambda *_: {"host_law_sha256": host_law, "installed_response_application": checked,
                                     "original_host_tapes": [{"tape_sha256": tape, "weight": 7},
                                                              {"tape_sha256": tape, "weight": 13}]},
                original_roster=lambda *_: {occurrence: 19, omitted: 1},
                component=CALCULATOR["component"], endpoints=CALCULATOR["endpoints"])

        result, provenance = transfer(statement)
        self.assertEqual(provenance["original_host_tape_mass"], 20)
        self.assertEqual(Fraction(provenance["unresolved_simulator_gap_upper"]), Fraction(1, 20))
        self.assertEqual(result["original_weighted_real_minus_installed"], {"lower": "1/10", "upper": "1/2"})
        with self.assertRaisesRegex(ValueError, "real-arm transfer changes the original representative scope"):
            transfer({**statement, "real_arm_transfer_sha256": put(
                {**real_document, "context": {**scope, "reference_environment_sha256": target}})})
        with self.assertRaisesRegex(ValueError, "duplicate or unknown"):
            transfer({**statement, "callback_equivalences": {tape: statement["callback_equivalences"][tape] * 2}})
        with self.assertRaisesRegex(ValueError, "trial law changes the original reference occurrence roster"):
            altered = document(joint)
            altered["tapes"][tape]["original_law_sha256"] = omitted
            transfer({**statement, "common_joint_trials_sha256": put(altered)})


if __name__ == "__main__":
    unittest.main()
