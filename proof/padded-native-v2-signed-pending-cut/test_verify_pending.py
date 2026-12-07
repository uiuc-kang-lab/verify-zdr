"""Check pending admission with archive-derived cuts and detached test signatures."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

import verify_pending as pending

SIBLING = pending.PROOF / "padded-native-v2-signed-return-cut"
sys.path.insert(0, str(SIBLING))
try:
    FIXTURE = runpy.run_path(str(SIBLING / "test_verified.py"))
finally:
    sys.path.remove(str(SIBLING))

CANONICAL = pending.SERIAL["GATE"].canonical
SOURCE_PIN = "cd" * 32


class VerifiedPending(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        FIXTURE["VerifiedReturn"].setUpClass.__func__(cls)
        script = """
import json, runpy, sys
source = runpy.run_path(sys.argv[1])
cases = []
for last in (-1, 1):
    socket, capture, _ = source["fixture"](source["FIRST"] + last, terminal="pending")
    cases.append((socket.hex(), capture))
print(json.dumps(cases))
"""
        source = pending.SERIAL["RETURN_PROJECTION"].with_name("test_project.py")
        cls.cuts = json.loads(subprocess.check_output([sys.executable, "-B", "-c", script, str(source)]))

    def stopped(self, body=False, guarded=False):
        directory = tempfile.TemporaryDirectory(prefix="signed-pending-")
        self.addCleanup(directory.cleanup)
        work = Path(directory.name)
        sockets, capture = json.loads(json.dumps(self.cuts[int(body)]))
        inputs = dict(self.identities)
        address, launch = inputs["address"], inputs["launch_id"]
        launcher = pending.SERIAL["BASE"]["launcher"]
        capture.update(address=address, launch_id=launch, client_sha256=launcher.CLIENT,
                       policy_sha256=launcher.POLICY, profile_sha256=pending.SERIAL["capture_sources"]())
        capture["serial"].update(address=address, epoch=launch)
        request = capture["serial"]["outstanding"]
        calls = json.loads(bytes.fromhex(sockets))["calls"]
        self.wrapper = calls[-1][5]
        capture.update(stop_before_ns=self.wrapper + 8, stop_after_ns=self.wrapper + 9)
        if guarded:
            inputs.update(relay_pid=42, relay_start_ticks=57)
        installation = pending.SERIAL["installation"](**inputs)
        if guarded:
            relay = json.loads(installation)["relay"]
            checks = [[ordinal, method, demand, before, before]
                      for ordinal, (leg, method, demand, _, before, _) in enumerate(calls)
                      if leg == pending.PROJECT["TCP"].RELAY]
            checks.append([request["ordinal"], request["method"], request["demand"],
                           self.wrapper + 1, self.wrapper + 2])
            capture["relay_custody"] = {
                **{k: relay[k] for k in ("pid", "start_ticks", "executable_sha256")},
                "binding": {"local_fd": 3, "local_identity": [5, 13], "local_address": ["127.0.0.1", 12345],
                            "relay_address": ["127.0.0.1", inputs["port"]], "relay_inode": 23, "relay_fds": [1, 2]},
                "enrollment_ns": [0, 0], "checks": checks,
            }
        files = dict(serial_capture=CANONICAL(capture), socket_returns=bytes.fromhex(sockets),
                     authorized_pending=CANONICAL(request))
        for name, data in files.items():
            inputs[name] = work / name
            inputs[name].write_bytes(data)
        inputs["challenge"] = capture["challenge"]
        inputs["installation_signature"] = work / "installation.sig"
        sign = FIXTURE["sign"]
        sign(self.operator, installation, inputs["installation_signature"])
        endorsement = pending.SERIAL["qualify"](**inputs)
        inputs["observer_signature"] = work / "observer.sig"
        sign(self.observer, endorsement, inputs["observer_signature"])
        frame = work / "frame.bin"
        frame.write_bytes(self.frame)
        lane = {"ticket": {"socket": address, "phase": 4, "offset": 4 if body else 0,
                           "budget": pending.SOURCE["RESPONSE_BYTES"] if body else 4},
                "have": 52736 if body else 0, "closed": False}
        return dict(inputs, current_request={**request, "address": address}, current_lane=lane, response_frame=frame)

    def timing(self, inputs):
        admitted = pending.verified_pending(**inputs)
        evidence = {
            "purpose": pending.TIMING_PURPOSE,
            "statement_sha256": admitted["statement_sha256"],
            "response_frame_sha256": admitted["response_frame_sha256"],
            "enrollment": admitted["enrollment"], "request": admitted["request"],
            "clock": pending.PROJECT["CLOCK"], "source_sha256": SOURCE_PIN,
            "local_fd": 3, "local_identity": [5, 13], "syscall": "recvfrom",
            "task": {"pid": 74, "tid": 75, "start_ticks": 14},
            "wrapper_before_ns": self.wrapper, "syscall_entry_ns": self.wrapper + 3,
            "pending_sample_ns": self.wrapper + 4, "not_returned_through_sample": True,
        }
        work = inputs["response_frame"].parent
        return dict(inputs, timing_evidence=work / "timing.json", timing_signature=work / "timing.sig",
                    expected_timing_source_sha256=SOURCE_PIN), evidence

    def sign_timing(self, inputs, evidence, key=None):
        encoded = CANONICAL(evidence)
        inputs["timing_evidence"].write_bytes(encoded)
        FIXTURE["sign"](self.observer if key is None else key, encoded, inputs["timing_signature"])

    def test_gate_admission_retains_exact_frontier_without_timed_observation(self):
        for body, guarded in ((False, False), (True, True)):
            with self.subTest(body=body, guarded=guarded):
                inputs = self.stopped(body=body, guarded=guarded)
                admitted = pending.verified_pending(**inputs)
                self.assertEqual(admitted["operation"], "verified_admitted_receive")
                self.assertIsNone(admitted["pending_observation"])
                self.assertEqual(admitted["model_lane"], inputs["current_lane"])
                self.assertEqual(admitted["request"]["demand"], 8734 if body else 4)
                self.assertEqual(admitted["prior_wrapper_after_ns"], self.wrapper)
                self.assertEqual(admitted["relay_precheck_bracket_ns"],
                                 [self.wrapper + 1, self.wrapper + 2] if guarded else None)
                self.assertEqual(bytes.fromhex(admitted["reached_prefix_hex"]), self.frame[:52740] if body else b"")

    def test_separate_signer_authenticated_entry_and_sample_produce_exact_typed_row(self):
        inputs, evidence = self.timing(self.stopped(body=True, guarded=True))
        self.sign_timing(inputs, evidence)
        verified = pending.verified_pending(**inputs)
        self.assertEqual(verified["operation"], "verified_original_pending_receive")
        self.assertEqual(verified["pending_observation"], {
            "address": inputs["address"], "sample_ns": self.wrapper + 4,
            "response": {"request": verified["request"], "entry_ns": self.wrapper,
                         "sample_ns": self.wrapper + 4, "returned": None},
        })
        self.assertEqual(verified["timing_provenance"]["syscall_entry_ns"], self.wrapper + 3)
        self.assertEqual(verified["timing_provenance"]["source_sha256"], SOURCE_PIN)

    def test_stale_or_wrong_binding_and_invalid_clock_are_rejected_even_if_signed(self):
        inputs, evidence = self.timing(self.stopped(body=True, guarded=True))
        for field, value, reason in (
                ("statement_sha256", "ab" * 32, "authorized original receive"),
                ("response_frame_sha256", "ab" * 32, "authorized original receive"),
                ("source_sha256", "ab" * 32, "authorized original receive"),
                ("local_identity", [5, 14], "authorized original receive"),
                ("not_returned_through_sample", 1, "authorized original receive"),
                ("syscall_entry_ns", self.wrapper + 1, "outside the original wrapper"),
                ("pending_sample_ns", self.wrapper + 9, "outside the original wrapper")):
            with self.subTest(field=field):
                self.sign_timing(inputs, {**evidence, field: value})
                with self.assertRaisesRegex(ValueError, reason):
                    pending.verified_pending(**inputs)

    def test_missing_signature_or_guard_or_wrong_signer_fails_closed(self):
        inputs, evidence = self.timing(self.stopped(guarded=True))
        self.sign_timing(inputs, evidence, key=self.operator)
        with self.assertRaisesRegex(ValueError, "signature"):
            pending.verified_pending(**inputs)
        with self.assertRaisesRegex(ValueError, "requires evidence, signature"):
            pending.verified_pending(**dict(inputs, timing_signature=None))
        unguarded, evidence = self.timing(self.stopped())
        self.sign_timing(unguarded, evidence)
        with self.assertRaisesRegex(ValueError, "requires signed original socket custody"):
            pending.verified_pending(**unguarded)

    def test_crossed_frontier_and_wrong_public_prefix_fail(self):
        inputs = self.stopped(body=True)
        with self.assertRaisesRegex(ValueError, "another outstanding receive"):
            pending.verified_pending(**dict(inputs, current_request=dict(inputs["current_request"], ordinal=0)))
        with self.assertRaisesRegex(ValueError, "differs from the signed outstanding receive frontier"):
            pending.verified_pending(**dict(inputs, current_lane=dict(inputs["current_lane"], have=3)))
        inputs["response_frame"].write_bytes(self.frame[:4] + bytes([self.frame[4] ^ 1]) + self.frame[5:])
        with self.assertRaisesRegex(ValueError, "differs from the signed received prefix"):
            pending.verified_pending(**inputs)


if __name__ == "__main__":
    unittest.main()
