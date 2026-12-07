"""Tests of the native V2 approval and observer bindings using ephemeral keys."""
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import check


class QualificationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        cls.client = cls.root / "client"
        with lzma.open(check.NATIVE / "nitro-client-x86.xz") as source, cls.client.open("wb") as target:
            shutil.copyfileobj(source, target)
        for role in ("operator", "observer"):
            key = cls.root / (role + ".key")
            subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256",
                            "-out", key], check=True, capture_output=True)
            subprocess.run(["openssl", "pkey", "-in", key, "-pubout", "-out", cls.root / (role + ".pub")],
                           check=True, capture_output=True)

    def setUp(self):
        directory = tempfile.TemporaryDirectory(dir=self.root)
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        archive = self.work / "archive"
        shutil.copytree(check.NATIVE / "native-client-session", archive)
        policy = self.work / "policy.json"
        shutil.copyfile(archive / "policy.json", policy)
        self.sign(policy, "operator")
        row = json.loads((check.NATIVE / "native-client-session-evidence.json").read_bytes())
        self.run_result = row["runs"][0]
        operator_key = self.root / "operator.pub"
        observer_key = self.root / "observer.pub"
        self.inputs = {
            "client": self.client, "policy": policy, "archive": archive,
            "operator_key": operator_key, "expected_operator_spki": check.sha(check.witness.public_der(operator_key)),
            "observer_key": observer_key, "expected_observer_spki": check.sha(check.witness.public_der(observer_key)),
            "verifier": self.root / "test-verifier",
            "expected_verifier_sha256": self.run_result["approval"]["verifier_sha256"],
        }
        patcher = patch.object(check.native, "replay", self.replay)
        patcher.start()
        self.addCleanup(patcher.stop)

    def sign(self, payload, role):
        signature = payload.with_name(payload.name + ".sig")
        subprocess.run(["openssl", "dgst", "-sha256", "-sign", self.root / (role + ".key"),
                        "-out", signature, payload], check=True, capture_output=True)
        return signature

    def replay(self, verifier, expected_pin, client, archive):
        # Leave actual Nitro replay to the integration command. Make the signed
        # observer statement commit to each snapshotted archive input here.
        self.assertNotEqual(client, self.inputs["client"])
        self.assertNotEqual(archive, self.inputs["archive"])
        self.assertEqual(client.read_bytes(), self.client.read_bytes())
        return {
            "native_client_sha256": check.launcher.CLIENT,
            "runs": [dict(self.run_result, archive_sha256={
                path.name: check.sha(path.read_bytes()) for path in archive.iterdir()
            })],
        }

    def test_observer_signature_and_archive_substitution(self):
        statement = self.work / "statement.json"
        statement.write_bytes(check.qualify(**self.inputs))
        self.assertEqual(json.loads(statement.read_bytes())["purpose"], check.PURPOSE)
        signature = self.sign(statement, "observer")
        outcome = json.loads(check.qualify(observer_signature=signature, **self.inputs))
        self.assertEqual(outcome["operation"], "verified_archival_review")
        self.assertEqual(outcome["statement_sha256"], check.sha(statement.read_bytes()))
        (self.inputs["archive"] / "cleanup.log").write_bytes(b"altered archive sidecar")
        with self.assertRaisesRegex(ValueError, "signature does not match pinned key"):
            check.qualify(observer_signature=signature, **self.inputs)

    def test_approval_pins_and_signing_components(self):
        with self.assertRaisesRegex(ValueError, "independently selected SPKI"):
            check.qualify(**dict(self.inputs, expected_operator_spki="0" * 64))
        with self.assertRaisesRegex(ValueError, "same signing components"):
            check.qualify(**dict(self.inputs, observer_key=self.inputs["operator_key"],
                                 expected_observer_spki=self.inputs["expected_operator_spki"]))
        self.sign(self.inputs["policy"], "observer")
        with self.assertRaisesRegex(ValueError, "signature does not match pinned key"):
            check.qualify(**self.inputs)

    def test_policy_and_client_substitution(self):
        fake_client = self.work / "wrong-client"
        fake_client.write_bytes(b"wrong binary")
        with self.assertRaisesRegex(ValueError, "client outside"):
            check.qualify(**dict(self.inputs, client=fake_client))
        archive_policy = self.inputs["archive"] / "policy.json"
        archive_policy.write_bytes(b"alien policy")
        with self.assertRaisesRegex(ValueError, "archive policy differs"):
            check.qualify(**self.inputs)
        self.inputs["policy"].write_bytes(b"alien policy")
        self.sign(self.inputs["policy"], "operator")
        with self.assertRaisesRegex(ValueError, "policy outside"):
            check.qualify(**self.inputs)

    def test_replayed_image_must_match_signed_policy(self):
        self.run_result["image_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "replayed session differs"):
            check.qualify(**self.inputs)


if __name__ == "__main__":
    unittest.main()
