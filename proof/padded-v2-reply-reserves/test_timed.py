"""Exercise protected pre-sign preparation and ordinary signed timing replay."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile
import unittest

import prepare_timed as timed


PRICING = timed.PRICING
RELEASE = timed.RELEASE
TIMING = timed.TIMING
BRANCH = RELEASE["BRANCH"]


class TimedPreparation(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="timed-branch-test-")
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.evidence = self.directory / "evidence"
        self.evidence.mkdir()
        self.key = self.directory / "fixture-key.pem"
        subprocess.run(["openssl", "ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", self.key],
                       check=True, capture_output=True)
        public = subprocess.run(["openssl", "pkey", "-in", self.key, "-pubout"], check=True, capture_output=True)
        self.public_key = self.put(public.stdout)
        self.request, self.action, self.reply = self.fixture()

    def put(self, value):
        data = value if type(value) is bytes else PRICING.canonical(value)
        digest = PRICING.digest(data)
        (self.evidence / digest).write_bytes(data)
        return digest

    def signed(self, format_name, body, **fields):
        raw = PRICING.canonical(body)
        signed = subprocess.run(["openssl", "dgst", "-sha256", "-sign", self.key],
                                input=raw, check=True, capture_output=True)
        return {"format": format_name, "statement_sha256": self.put(raw), "signature_sha256": self.put(signed.stdout),
                "observer_key_sha256": self.public_key, **fields}

    def fixture(self, *, native=None):
        person = "timed original fixture"
        tape = self.put(b"original tape")
        law = self.put({"format": RELEASE["LAW_FORMAT"], "tapes": [{"tape_sha256": tape, "weight": 1}]})
        history = self.put(b"original full root history")
        view = self.put(b"original public root history")
        if native is None:
            action = self.put(b"original action")
            reply = self.put(b"original complete reply")
            projection = self.put(b"original projected reply")
            sample = {"clock_sha256": self.put(b"original clock"), "observation_sha256": self.put(b"original observation"),
                      "sample_ns": 27, "earliest_ns": 10, "latest_ns": 20, "returned_ns": 20,
                      "pending_reply_sha256": None, "done_reply_sha256": reply}
        else:
            action, reply, projection, sample = native
        last_history = self.put([BRANCH["HISTORY"], history, action, reply])
        last_view = self.put([BRANCH["PUBLIC_HISTORY"], view, action, projection])
        left, right = self.put(b"left child"), self.put(b"right child")
        left_complete = {"successor_sha256": left, "reply_sha256": reply, "weight": 1}
        right_complete = {"successor_sha256": right, "reply_sha256": reply, "weight": 2}
        left_absent = {"successor_sha256": self.put(b"left absent"), "reply_sha256": None, "weight": 1}
        right_absent = {"successor_sha256": self.put(b"right absent"), "reply_sha256": None, "weight": 1}
        node_actions = {action: {"left": [left_complete, dict(left_complete), left_absent],
                                 "right": [right_complete, right_absent], "joint": []}}
        branch = {"format": BRANCH["FORMAT"], "orientation": "real", "host_tape_sha256": tape,
                  "history_sha256": history, "width": 3, "depth": 1,
                  "roots": [{"attachment_sha256": self.put(b"original attachment"), "weight": 2, "node": 0}],
                  "nodes": [
                      {"depth": 1, "left_state_sha256": self.put(b"initial left state"),
                       "right_state_sha256": self.put(b"initial right state"), "history_sha256": history,
                       "public_history_sha256": view, "actions": node_actions},
                      {"depth": 0, "left_state_sha256": left, "right_state_sha256": right,
                       "history_sha256": last_history, "public_history_sha256": last_view, "actions": {}},
                  ]}
        policy = {"format": RELEASE["POLICY"]["FORMAT"], "host_law_sha256": law,
                  "policy_sha256": self.put(b"original host strategy"), "terminal_test_sha256": self.put(b"terminal test"),
                  "initial_public_history_sha256": view, "public_replies": {reply: projection},
                  "choices": {tape: {view: action}}}
        context = {"profile_sha256": PRICING.digest((RELEASE["PROFILE"] / "evidence.json").read_bytes()),
                   "proof_sha256": PRICING.digest((RELEASE["THEOREMS"]["optional_ticket"] / "evidence.json").read_bytes()),
                   "host_law_sha256": law, "host_policy_sha256": self.put(policy), "population_audit_sha256": None,
                   "shared": {"workload_sha256": self.put(person.encode()), "roster_sha256": self.put(b"roster"),
                              "roster_mass": 3, "workers": 1, "fuel": 1}}
        authority = RELEASE["ACTION_SUPPORT"]
        selection = self.signed(authority["FORMAT"],
                                {"format": authority["STATEMENT"], "context": context, "actions": {view: [action]}})
        context = {**context, "all_action_support_sha256": self.put(selection)}
        tables = {action: {"left": [sample, sample, None], "right": [sample, None]}}
        request = {"format": timed.FORMAT, "context": context, "source_sha256": self.put(b"reviewed timing source"),
                   "branch": branch, "plans": [{action: {"eligible_children": [1]}}, {}], "timing": [tables, {}]}
        return request, action, reply

    def replay(self, report, request):
        body = report["timing_statement"]
        selection = self.signed(TIMING["FORMAT"], body, source_sha256=request["source_sha256"])
        actions, roles = TIMING["load"](selection, request["context"], PRICING,
                                       lambda selected: RELEASE["read_signed"](self.evidence, selected))
        branch = report["prepared"]["branch"]
        policy, allowed, _, _ = timed.selected_scope(self.evidence, request["context"], request["source_sha256"])
        branch_pin = report["branch_sha256"]
        cache = {}

        def timing(index, action, tables, role_map):
            key = TIMING["action_key"](PRICING, branch_pin, index, action)

            def native(sample, reply, native_roles):
                RELEASE["verify_original_native_timing"](
                    self.evidence, sample, reply, action, policy, cache, native_roles)

            return TIMING["uncertified"](PRICING, actions.pop(key, None), tables, role_map, native)

        result, branch_roles = BRANCH["replay"](
            branch, orientation=branch["orientation"], tape_pin=branch["host_tape_sha256"],
            arm={"width": branch["width"], "depth": branch["depth"], "roots": [
                {"weight": branch["roots"][0]["weight"], "reserve": report["prepared"]["root_reserves"][0]}]},
            attached_roots=None, pricing=PRICING, optional_ticket=True, host_policy=policy, all_actions=allowed,
            timing=timing,
        )
        self.assertEqual(actions, {})
        timed.EVIDENCE["matched_files"](self.evidence, {**roles, **branch_roles})
        return result

    def test_signed_round_trip_uses_only_final_branch_digest_and_private_artifacts(self):
        before = deepcopy(self.request)
        request_path = self.directory / "request.json"
        request_path.write_bytes(PRICING.canonical(self.request))
        output = self.directory / "prepared"
        report_pin = timed.publish(request_path, self.evidence, output)
        raw = (output / report_pin).read_bytes()
        self.assertEqual(PRICING.digest(raw), report_pin)
        report = json.loads(raw)
        self.assertEqual(self.request, before)
        self.assertEqual(report["prepared"]["computed_retained_weight"], 4)
        original = PRICING.digest(PRICING.canonical(self.request["branch"]))
        branch_pin, statement_pin = report["branch_sha256"], report["timing_statement_sha256"]
        self.assertNotEqual(branch_pin, original)
        self.assertEqual(set(report["timing_statement"]["actions"]),
                         {TIMING["action_key"](PRICING, branch_pin, 0, self.action)})
        self.assertNotIn(TIMING["action_key"](PRICING, original, 0, self.action), report["timing_statement"]["actions"])
        self.assertNotIn("signature_sha256", report["timing_statement"])
        self.assertEqual(report["statement_coverage"], "single_prepared_original_branch")
        self.assertEqual(set(p.name for p in output.iterdir()), {report_pin, branch_pin, statement_pin})
        self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o700)
        for path in output.iterdir():
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)
            self.assertEqual(PRICING.digest(path.read_bytes()), path.name)
        self.assertEqual(self.replay(report, self.request)["computed_retained_weight"], 4)
        with self.assertRaises(FileExistsError):
            timed.publish(request_path, self.evidence, output)
        self.assertEqual((output / report_pin).read_bytes(), raw)

    def test_one_unresolved_duplicate_blocks_the_whole_complete_reply(self):
        self.request["timing"][0][self.action]["left"][1] = None
        report = timed.prepare(self.request, self.evidence)
        self.assertEqual(report["prepared"]["root_reserves"], [0])
        key = TIMING["action_key"](PRICING, report["branch_sha256"], 0, self.action)
        self.assertEqual(report["timing_exclusions"][key], [self.reply])
        self.assertEqual(self.replay(report, self.request)["computed_retained_weight"], 0)
        self.request["timing"][0] = {}
        report = timed.prepare(self.request, self.evidence)
        self.assertEqual(report["prepared"]["root_reserves"], [0])
        self.assertEqual(report["timing_statement"]["actions"], {})

    def test_tampered_source_and_wrong_action_scope_are_rejected(self):
        source = self.evidence / self.request["source_sha256"]
        original = source.read_bytes()
        source.write_bytes(b"modified timing source")
        with self.assertRaisesRegex(ValueError, "evidence digest mismatch.*source_sha256"):
            timed.prepare(self.request, self.evidence)
        source.write_bytes(original)
        self.request["timing"][0][self.put(b"unregistered action")] = self.request["timing"][0][self.action]
        with self.assertRaisesRegex(ValueError, "outside the exact original qualified scope"):
            timed.prepare(self.request, self.evidence)

    def test_native_return_fixture_checks_the_actual_action_and_observation(self):
        release_tests = timed.PROOF / "padded-v2-serial-release-bound"
        sys.path.insert(0, str(release_tests))
        try:
            cases = runpy.run_path(str(release_tests / "test_check.py"))
        finally:
            sys.path.remove(str(release_tests))
        case = cases["ReleaseBound"]("runTest")
        self.addCleanup(case.doCleanups)
        case.setUp()
        replay, cut, canonical, *_ = case.native_cut_fixture("returned_response")
        for path in case.directory.iterdir():
            if path.is_file() and len(path.name) == 64 and PRICING.digest(path.read_bytes()) == path.name:
                self.put(path.read_bytes())
        native = RELEASE["NATIVE_TIMING"]
        route = replay["route_witness_sha256"]
        public, complete, clock = native["observation_records"](route, cut)
        public_pin, reply_pin, clock_pin = (self.put(value) for value in (public, complete, clock))
        action = self.put({"format": native["ACTION"], "signal_hex": "ab", "ticket": public["packet_receive"]["ticket"]})
        descriptor = self.put({"format": native["FORMAT"], **{key: replay[key]
                               for key in ("route_witness_sha256", "current_request", "current_lane")}})
        observed = cut["stopped"]["response"]
        sample = {"native_return_sha256": descriptor, "observation_sha256": self.put(canonical(cut)),
                  "clock_sha256": clock_pin, "sample_ns": observed["sample_ns"], "earliest_ns": observed["entry_ns"],
                  "latest_ns": observed["returned"]["after_ns"], "returned_ns": observed["returned"]["after_ns"],
                  "pending_reply_sha256": None, "done_reply_sha256": reply_pin}
        request, action, _ = self.fixture(native=(action, reply_pin, public_pin, sample))
        report = timed.prepare(request, self.evidence)
        self.assertIn(f"original_timing.native_return.{descriptor}", report["matched_evidence"])
        self.assertEqual(self.replay(report, request)["computed_retained_weight"], 4)
        request["timing"][0][action]["left"][0] = {**sample, "sample_ns": sample["sample_ns"] + 1}
        with self.assertRaisesRegex(ValueError, "differs from the original native observation"):
            timed.prepare(request, self.evidence)


if __name__ == "__main__":
    unittest.main()
