"""Test guarded lease and retirement with owned processes and temporary signing keys."""
from concurrent.futures import ThreadPoolExecutor
import json
import lzma
import os
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

import custody

Q = custody.QUALIFY
QUAL_PATH = custody.PROOF / "padded-native-v2-serial-qualification"
sys.path.insert(0, str(QUAL_PATH))
try:
    HELPERS = runpy.run_path(str(QUAL_PATH / "test_qualify.py"))
finally:
    sys.path.remove(str(QUAL_PATH))
sign = HELPERS["sign"]
ARCHIVE = HELPERS["ARCHIVE"]
LAUNCH = "i-0db0389bf245d2b27-enc1a236c23611fd3c"


class LaunchCustody(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        keys = tempfile.TemporaryDirectory(prefix="serial-host-custody-keys-")
        cls.addClassCleanup(keys.cleanup)
        work = Path(keys.name)
        cls.operator, operator_pub, operator_pin = HELPERS["key"](work, "operator")
        cls.observer, observer_pub, observer_pin = HELPERS["key"](work, "observer")
        policy = work / "policy.json"
        policy.write_bytes((ARCHIVE / "policy.json").read_bytes())
        sign(cls.operator, policy.read_bytes(), policy.with_suffix(".json.sig"))
        client = work / "client"
        client.write_bytes(lzma.decompress((ARCHIVE.parent / "nitro-client-x86.xz").read_bytes()))
        cls.selected = dict(client=client, policy=policy, operator_key=operator_pub, observer_key=observer_pub,
                            expected_operator_spki=operator_pin, expected_observer_spki=observer_pin,
                            address=9, launch_id=LAUNCH, port=8010, enclave_cid=34)

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="serial-host-custody-")
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.directory = self.work / "controller"
        self.directory.mkdir(mode=0o700)
        self.relay = subprocess.Popen([sys.executable, "-B", "-c", "import sys; sys.stdin.buffer.read()"],
                                      stdin=subprocess.PIPE)
        self.addCleanup(self.finish)
        self.pidfd = os.pidfd_open(self.relay.pid)
        self.addCleanup(os.close, self.pidfd)
        with custody.DESCRIPTORS(self.relay.pid, self.pidfd) as held:
            start = custody.start_ticks(held)
        self.selected = dict(self.selected, relay_pid=self.relay.pid, relay_start_ticks=start)
        self.launch = self.work / "launch.json"
        self.launch.write_bytes(custody.GATE.canonical({"EnclaveID": LAUNCH, "EnclaveCID": 34, "ProcessID": 57}))
        self.launch_pin = custody.BASE["sha"](self.launch.read_bytes())
        self.installation = self.work / "installation.sig"
        sign(self.operator, Q["installation"](**self.selected), self.installation)
        self.inventory = self.work / "inventory.json"
        self.inventory.write_bytes(b"[]\n")
        self.observer_signature = self.work / "retirement.sig"

    def finish(self):
        self.relay.stdin.close()
        self.relay.wait(timeout=3)

    def reserve(self, **other):
        options = dict(self.selected, launch=self.launch, expected_launch_sha256=self.launch_pin,
                       relay_pidfd=self.pidfd, installation_signature=self.installation)
        return custody.reserve(self.directory, **dict(options, **other))

    def capture(self, lease, action, **controls):
        with patch.dict(Q, {"capture_authorized": action}):
            lease.capture(output=self.work / "session", journal=self.work / "protected.json", timeout=2, **controls)

    def readiness(self):
        verifier = runpy.run_path(str(custody.READINESS))
        profile = Q["selected_profile"]()["selected_fixed_profile"]
        before = self.work / "before.json"
        running = self.work / "running.json"
        before.write_bytes(b"[]\n")
        launch = json.loads(self.launch.read_bytes())
        running.write_bytes(custody.GATE.canonical([
            {**launch, "State": "RUNNING", "Flags": "NONE", "Measurements": profile["pcrs"]},
        ]))
        before_pin, running_pin = (custody.BASE["sha"](path.read_bytes()) for path in (before, running))
        snapshots = self.work / "readiness"
        snapshots.mkdir()
        statement = verifier["setup"](
            snapshots, **self.selected, installation_signature=self.installation, before=before,
            launch=self.launch, running=running, expected_before_sha256=before_pin,
            expected_running_sha256=running_pin, expected_launch_sha256=self.launch_pin)
        relay = statement["relay"]
        statement["listener_sample"] = {
            "pid": relay["pid"], "start_ticks": relay["start_ticks"],
            "executable_sha256": relay["executable_sha256"],
            "listener": {"port": relay["port"], "inode": 22, "fd": 3},
            "monotonic_bracket_ns": [10, 20],
        }
        payload = custody.GATE.canonical(statement)
        document = self.work / "readiness.json"
        document.write_bytes(payload)
        signature = self.work / "readiness.sig"
        sign(self.observer, payload, signature)
        return custody.ReadinessEvidence(before, running, before_pin, running_pin, document, signature)

    def test_holder_uses_signed_snapshots_and_live_original_pidfd(self):
        with self.reserve() as lease:
            claim_path = self.directory / custody.ACTIVE
            self.assertEqual(custody.BASE["sha"](claim_path.read_bytes()), lease.claim_sha256)
            self.assertEqual(stat.S_IMODE(claim_path.stat().st_mode), 0o600)
            snapshot = self.launch.read_bytes()
            self.launch.write_bytes(b"replaced")

            def original(**arguments):
                self.assertEqual(arguments["launch"].read_bytes(), snapshot)
                self.assertEqual(arguments["relay_pid"], self.relay.pid)
                self.assertTrue(arguments["stop_on_complete_response"])
                self.assertIsNone(arguments["stop_after_response"])
                with custody.DESCRIPTORS(self.relay.pid, arguments["relay_pidfd"]):
                    pass

            self.capture(lease, original, stop_on_complete_response=True)
            with self.assertRaisesRegex(ValueError, "already been attempted"):
                self.capture(lease, original)

    def test_competing_controller_and_error_leave_latch(self):
        with self.reserve() as lease:
            tool = """
from contextlib import ExitStack
import sys
from custody import host_lock
try:
    with ExitStack() as handles:
        host_lock(sys.argv[1], handles)
except ValueError as error:
    print(error)
else:
    raise SystemExit(1)
"""
            result = subprocess.check_output([sys.executable, "-B", "-c", tool, self.directory],
                                             cwd=Path(__file__).resolve().parent, text=True)
            self.assertIn("another cooperating trusted controller", result)

            def fail(**_):
                raise InterruptedError("fixture capture did not finish")

            with self.assertRaises(InterruptedError):
                self.capture(lease, fail)
        self.assertTrue((self.directory / custody.ACTIVE).is_file())
        with self.assertRaisesRegex(ValueError, "needs trusted retirement"):
            self.reserve()

    def test_readiness_checks_the_reserved_installation_before_forwarding_and_can_retry(self):
        evidence = self.readiness()
        payload = evidence.statement.read_bytes()
        original_running = evidence.running.read_bytes()
        attempts = []
        with self.reserve() as lease:
            active = self.directory / custody.ACTIVE
            original_claim = active.read_bytes()
            original_launch = self.launch.read_bytes()
            self.launch.write_bytes(b"changed source after reserve")
            sign(self.operator, payload, evidence.observer_signature)
            with self.assertRaisesRegex(ValueError, "signature does not match"):
                self.capture(lease, lambda **arguments: attempts.append(arguments), readiness=evidence)
            self.assertEqual(attempts, [])
            self.assertEqual(active.read_bytes(), original_claim)
            with self.assertRaisesRegex(ValueError, "has not reached its end"):
                lease.retirement_statement(self.inventory)

            sign(self.observer, payload, evidence.observer_signature)
            evidence.running.write_bytes(b"[]")
            with self.assertRaisesRegex(ValueError, "independent SHA-256"):
                self.capture(lease, lambda **arguments: attempts.append(arguments), readiness=evidence)
            self.assertEqual(attempts, [])
            self.assertEqual(active.read_bytes(), original_claim)
            evidence.running.write_bytes(original_running)

            active.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "active latch no longer matches"):
                self.capture(lease, lambda **arguments: attempts.append(arguments), readiness=evidence)
            self.assertEqual(attempts, [])
            active.write_bytes(original_claim)
            self.capture(lease, lambda **arguments: attempts.append(arguments["launch"].read_bytes()),
                         readiness=evidence)
            self.assertEqual(attempts, [original_launch])
            with self.assertRaisesRegex(ValueError, "already been attempted"):
                self.capture(lease, lambda **_: self.fail("the protected capture ran twice"), readiness=evidence)

    def test_concurrent_capture_cannot_forward_while_readiness_is_checked(self):
        evidence = self.readiness()
        checking = Event()
        release_check = Event()
        forwarded = []
        with self.reserve() as lease, ThreadPoolExecutor(max_workers=1) as pool:
            real_verify = lease._verify_readiness

            def paused(evidence):
                checking.set()
                if not release_check.wait(5):
                    raise TimeoutError("did not release readiness fixture")
                real_verify(evidence)

            with patch.object(lease, "_verify_readiness", side_effect=paused), patch.dict(
                    Q, {"capture_authorized": lambda **_: forwarded.append("started")}):
                controls = dict(output=self.work / "session", journal=self.work / "protected.json", timeout=2)
                admitted = pool.submit(lease.capture, **controls, readiness=evidence)
                try:
                    self.assertTrue(checking.wait(5))
                    with self.assertRaisesRegex(ValueError, "holds the protected capture admission"):
                        lease.capture(**controls)
                    self.assertEqual(forwarded, [])
                finally:
                    release_check.set()
                admitted.result(timeout=5)
                self.assertEqual(forwarded, ["started"])

    def test_retirement_requires_exit_inventory_and_independent_signature_then_refuses_replay(self):
        with self.reserve() as lease:
            with self.assertRaisesRegex(ValueError, "has not reached its end"):
                lease.retirement_statement(self.inventory)
            self.capture(lease, lambda **_: None)
            with self.assertRaisesRegex(ValueError, "has not exited"):
                lease.retirement_statement(self.inventory)
            self.finish()
            self.inventory.write_bytes(custody.GATE.canonical([{"EnclaveID": LAUNCH}]))
            with self.assertRaisesRegex(ValueError, "still present"):
                lease.retirement_statement(self.inventory)
            self.inventory.write_bytes(b"[]\n")
            payload = lease.retirement_statement(self.inventory)
            sign(self.operator, payload, self.observer_signature)
            with self.assertRaisesRegex(ValueError, "signature does not match"):
                lease.retire(self.inventory, self.observer_signature)
            sign(self.observer, payload, self.observer_signature)
            self.inventory.write_bytes(b"[ ]\n")
            with self.assertRaisesRegex(ValueError, "signature does not match"):
                lease.retire(self.inventory, self.observer_signature)
            self.inventory.write_bytes(b"[]\n")
            receipt = json.loads(lease.retire(self.inventory, self.observer_signature))
            self.assertEqual(receipt["retirement"]["claim_sha256"], lease.claim_sha256)
        self.assertFalse((self.directory / custody.ACTIVE).exists())
        with self.assertRaisesRegex(ValueError, "already consumed"):
            self.reserve()

    def test_crossed_launch_and_operator_signature_cannot_claim(self):
        original = self.launch.read_bytes()
        self.launch.write_bytes(b'{"EnclaveCID":35}\n')
        with self.assertRaisesRegex(ValueError, "independent digest"):
            self.reserve()
        self.launch.write_bytes(original)
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            self.reserve(enclave_cid=35)
        self.assertFalse((self.directory / custody.ACTIVE).exists())


if __name__ == "__main__":
    unittest.main()
