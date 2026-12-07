"""Check live listener attribution and signed replay with harmless fixtures."""
import json
import lzma
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import readiness as r

QUALIFIER = r.PROOF / "padded-native-v2-serial-qualification"
sys.path.insert(0, str(QUALIFIER))
try:
    HELPERS = runpy.run_path(str(QUALIFIER / "test_qualify.py"))
finally:
    sys.path.remove(str(QUALIFIER))
sign = HELPERS["sign"]
ARCHIVE = HELPERS["ARCHIVE"]


class ReadinessTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        work = Path(directory.name)
        cls.operator, op, op_pin = HELPERS["key"](work, "operator")
        cls.observer, obs, obs_pin = HELPERS["key"](work, "observer")
        policy = work / "policy.json"
        policy.write_bytes((ARCHIVE / "policy.json").read_bytes())
        sign(cls.operator, policy.read_bytes(), policy.with_suffix(".json.sig"))
        client = work / "client"
        client.write_bytes(lzma.decompress((ARCHIVE.parent / "nitro-client-x86.xz").read_bytes()))
        cls.launch_info = json.loads((ARCHIVE / "launch.json").read_bytes())
        cls.report = json.loads((ARCHIVE / "result.json").read_bytes())
        cls.selected = dict(client=client, policy=policy, operator_key=op, observer_key=obs,
                            expected_operator_spki=op_pin, expected_observer_spki=obs_pin, address=8,
                            launch_id=cls.launch_info["EnclaveID"], enclave_cid=cls.launch_info["EnclaveCID"])

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.process = subprocess.Popen([sys.executable, "-B", "-c", """
import socket,sys
with socket.socket() as listener:
    listener.bind(("127.0.0.1",0))
    listener.listen(1)
    print(listener.getsockname()[1], flush=True)
    sys.stdin.buffer.read()
"""], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.addCleanup(self.close_child)
        self.pidfd = os.pidfd_open(self.process.pid)
        self.addCleanup(os.close, self.pidfd)
        self.port = int(self.process.stdout.readline())
        with r.CUSTODY["DESCRIPTORS"](self.process.pid, self.pidfd) as relay:
            self.start = r.CUSTODY["start_ticks"](relay)
        self.identity = dict(self.selected, port=self.port, relay_pid=self.process.pid, relay_start_ticks=self.start)
        self.args = dict(self.identity)
        records = {"before": r.GATE.canonical(self.report["initial_enclaves"]),
                   "launch": (ARCHIVE / "launch.json").read_bytes(), "running": r.GATE.canonical(self.report["running"])}
        for name, data in records.items():
            self.args[name] = self.work / name
            self.args[name].write_bytes(data)
            self.args[f"expected_{name}_sha256"] = r.BASE["sha"](data)
        self.args["installation_signature"] = self.work / "installation.sig"
        sign(self.operator, r.Q["installation"](**self.identity), self.args["installation_signature"])

    def close_child(self):
        self.process.stdin.close()
        self.process.wait(timeout=2)
        self.process.stdout.close()

    def capture(self):
        selected = r.Q["selected_profile"]()["selected_fixed_profile"]

        def mocked_sample(*, pid, pidfd, start_ticks, expected_sha256, port):
            self.assertEqual(expected_sha256, selected["relay_sha256"])
            fixture_hash = r.BASE["sha"](Path(sys.executable).read_bytes())
            observed = sample(pid=pid, pidfd=pidfd, start_ticks=start_ticks, expected_sha256=fixture_hash, port=port)
            return dict(observed, executable_sha256=expected_sha256)

        sample = r.sample_listener
        with patch.object(r, "sample_listener", side_effect=mocked_sample):
            payload = r.prepare(**self.args, relay_pidfd=self.pidfd)
        statement = self.work / "ready.json"
        signature = self.work / "ready.sig"
        statement.write_bytes(payload)
        sign(self.observer, payload, signature)
        return payload, dict(self.args, statement=statement, observer_signature=signature)

    def test_real_owned_listener_needs_current_pidfd_executable_and_port(self):
        args = dict(pid=self.process.pid, pidfd=self.pidfd, start_ticks=self.start,
                    expected_sha256=r.BASE["sha"](Path(sys.executable).read_bytes()), port=self.port)
        observed = r.sample_listener(**args)
        self.assertEqual(observed["listener"]["port"], self.port)
        self.assertGreater(observed["listener"]["inode"], 0)
        for field, value, error in (("pid", os.getpid(), "another authorized relay"),
                                    ("start_ticks", self.start + 1, "start tick differs"),
                                    ("expected_sha256", "0" * 64, "executable differs"),
                                    ("port", 1, "unique idle listener")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                r.sample_listener(**dict(args, **{field: value}))

    def test_replays_independent_readiness_and_exact_lease(self):
        payload, verified = self.capture()
        store = self.work / "lease"
        store.mkdir(mode=0o700)
        with r.CUSTODY["reserve"](store, launch=self.args["launch"], relay_pidfd=self.pidfd,
                                  expected_launch_sha256=self.args["expected_launch_sha256"],
                                  installation_signature=self.args["installation_signature"], **self.identity) as lease:
            output = json.loads(r.verify(**verified, lease_claim=store / "active.json",
                                         expected_lease_sha256=lease.claim_sha256))
            self.assertEqual(output["statement_sha256"], r.BASE["sha"](payload))
            self.assertEqual(output["lease_claim_sha256"], lease.claim_sha256)
            altered = self.work / "crossed.json"
            claim = json.loads((store / "active.json").read_bytes())
            claim["launch_sha256"] = "0" * 64
            wrong = r.GATE.canonical(claim)
            altered.write_bytes(wrong)
            with self.assertRaisesRegex(ValueError, "local lease does not bind"):
                r.verify(**verified, lease_claim=altered, expected_lease_sha256=r.BASE["sha"](wrong))

    def test_rejects_wrong_inventory_measurement_and_observer_key(self):
        payload, verified = self.capture()
        sign(self.operator, payload, verified["observer_signature"])
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            r.verify(**verified)
        running = json.loads(verified["running"].read_bytes())
        running[0]["Measurements"]["PCR2"] = "0" * 96
        changed = r.GATE.canonical(running)
        verified["running"].write_bytes(changed)
        with self.assertRaisesRegex(ValueError, "independent SHA-256"):
            r.verify(**verified)
        verified["expected_running_sha256"] = r.BASE["sha"](changed)
        with self.assertRaisesRegex(ValueError, "live measurements differ"):
            r.verify(**verified)


if __name__ == "__main__":
    unittest.main()
