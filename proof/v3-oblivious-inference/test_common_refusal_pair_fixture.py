import hashlib
import json
from pathlib import Path
import tarfile
import unittest

from pipe_probe_windows import common_effect_schedule, compare, evaluate_covering_timers, fit_archived_pairs, joint_origin_schedule
from sidecar_writer_cost import check as sidecar_cost
from test_common_sidecar_report_fixture import report_capture
from test_pipe_probe_windows import archived_windows


class CommonRefusalPairTest(unittest.TestCase):
    def test_signed_pairs_match_archived_costs_and_timing_brackets(self):
        root = Path(__file__).parent
        modules = set()
        covers = [root/"common-refusal-pair-fixture"/case for case in ("refused", "admitted", "presealed-admitted")]
        covers.extend(root/"native-gate-fixture"/case for case in ("refused", "admitted", "holdout-admitted", "preframed-admitted", "prelaunched-refused"))
        for cover in covers:
            holdout = cover.name == "holdout-admitted"
            case = cover.name.rsplit("-",1)[-1]
            gated = cover.parent.name == "native-gate-fixture"
            answer = b"" if case == "refused" else b"2 +"
            genuine = root/"common-refusal-genuine-fixture"/case
            pair = json.loads((cover/"pair.json").read_bytes())
            signed = json.loads((genuine/"genuine.json").read_bytes())
            provenance = json.loads((cover/"provenance.json").read_bytes())
            self.assertEqual(pair["profile"], signed["profile"])
            self.assertEqual(pair["signed_modules"]["genuine"], signed["signed_module"])
            self.assertEqual(pair["genuine_writer_cost"], signed["genuine_writer_cost"])
            self.assertTrue(pair["same_observed_outcome"])
            modules.update(pair["signed_modules"].values())
            record = (cover.parent/case if gated else cover)/"private.record"
            for path, key in ((cover/"cover.tar.gz", "cover"), (genuine/"genuine.tar.gz", "genuine"),
                              (record, "private_record")):
                self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), provenance["sha256"][key])
            completion = report_capture(cover)
            self.assertEqual("presealed_sidecar_fd" in pair, gated or cover.name == "presealed-admitted")
            self.assertEqual("prelaunched_sidecar" in pair, cover.name == "prelaunched-refused")
            if cover.name == "preframed-admitted":
                raw = record.read_bytes()[1:]
                self.assertEqual(hashlib.sha256(raw).hexdigest(), provenance["sha256"]["raw_prompt"])
                self.assertEqual(pair["owner_admission"]["file_read_returns"], [65,0])
            self.assertEqual(completion["receipt"], int(bool(answer)))
            self.assertEqual(completion["slot_ns"], pair["sidecar_slot_ns"])
            with tarfile.open(cover/"cover.tar.gz") as archive:
                rows = archive.extractfile(f"cover/checkpoint.timer.{completion['decoder_pid']}").read().decode().splitlines()
                run = json.load(archive.extractfile("cover/result.json"))
            def module_id(value):
                instance, enclave = value.rsplit("-enc", 1)
                return instance, int(enclave, 16)
            self.assertEqual(module_id(pair["signed_modules"]["cover"]), module_id(run["launch"]["EnclaveID"]))
            self.assertEqual(sidecar_cost(rows, len(answer), completion["exit_code"], gated=gated), pair["sidecar_writer_cost"])
            if gated:
                self.assertEqual(pair["sidecar_writer_cost"]["gate_entry_through_exit"], 46_107_129)
            left, right = archived_windows(genuine, "genuine"), archived_windows(cover, "cover")
            self.assertEqual((left[0], right[0]), (answer, answer))
            if gated:
                offsets = []
                for path, role in ((genuine, "genuine"), (cover, "cover")):
                    with tarfile.open(path/f"{role}.tar.gz") as archive:
                        receipt = json.load(archive.extractfile(f"{role}/session/summary.json"))["readiness"]
                    offsets.append(receipt["observed_ns"] - receipt["deadline_ns"])
                joint = joint_origin_schedule(left[2], right[2], *offsets)
                if holdout:
                    training = []
                    for label in ("admitted", "refused"):
                        raw = (cover.parent/label/"pair.json").read_bytes()
                        self.assertEqual(hashlib.sha256(raw).hexdigest(), provenance["training_pairs_sha256"][label])
                        training.append(json.loads(raw))
                    fitted = fit_archived_pairs(training)
                    frozen = (json.dumps(fitted,indent=2)+"\n").encode()
                    self.assertEqual(hashlib.sha256(frozen).hexdigest(), provenance["frozen_fit_sha256"])
                    evaluation = evaluate_covering_timers(fitted, pair)
                    self.assertEqual(evaluation, json.loads((cover/"evaluation.json").read_bytes()))
                    self.assertTrue(evaluation["publish"]["cover"]["all_cuts_covered"])
                    close = evaluation["close"]["cover"]
                    self.assertTrue(close["some_cut_covered"])
                    self.assertFalse(close["all_cuts_covered"])
                elif cover.name == case:
                    self.assertEqual(joint["minimum_max_effect_difference_ns"], 229_326 if answer else 292_034)
                if "joint_origin_pipe_schedule" in pair:
                    self.assertEqual(joint, pair["joint_origin_pipe_schedule"])
                for key, times in joint["cutoff_relative_effects"].items():
                    for i, (role, windows) in enumerate((("genuine", left), ("cover", right))):
                        cut = times[role+"_ns"] - offsets[i]
                        self.assertLessEqual(windows[1][key][0], cut)
                        self.assertLessEqual(cut, windows[1][key][1])
            for origin, bounds in (("receipt", (left[1], right[1])), ("cutoff", (left[2], right[2]))):
                probes = compare(*bounds, answer)
                probes["common_effect_schedule"] = common_effect_schedule(*bounds)
                self.assertEqual(probes, pair[origin+"_relative_kernel_probes"])
        self.assertEqual(len(modules), 10)
