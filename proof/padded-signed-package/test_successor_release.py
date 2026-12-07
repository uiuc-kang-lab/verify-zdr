"""Exercise signatures and independent selections with temporary keys and synthetic assets."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import successor_release


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect_fixture(eif, client, relay, policy):
    assets = {"eif": eif, "client": client, "relay": relay, "policy": policy}
    return {role: {"sha256": digest(path.read_bytes()), "bytes": path.stat().st_size}
            for role, path in assets.items()}


class SuccessorRelease(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.assets = tuple(self.root / name for name in ("eif", "client", "relay", "policy"))
        for path in self.assets:
            path.write_bytes(("Synthetic test " + path.name).encode("ascii"))
        self.receipt = self.root / "test-receipt.json"
        self.signature = self.root / "test-receipt.sig"
        self.key, self.pub, self.signer = self.keypair("chosen")
        inspector = patch.object(successor_release.successor_inputs, "inspect", side_effect=inspect_fixture)
        self.inspect = inspector.start()
        self.addCleanup(inspector.stop)
        self.report = successor_release.approve(*self.assets, self.key, self.receipt, self.signature)
        self.pin = digest(self.receipt.read_bytes())

    def keypair(self, name):
        key = self.root / (name + "-private.pem")
        pub = self.root / (name + "-public.pem")
        subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt",
                        "ec_paramgen_curve:prime256v1", "-out", key], check=True, capture_output=True)
        subprocess.run(["openssl", "pkey", "-in", key, "-pubout", "-out", pub],
                       check=True, capture_output=True)
        der = subprocess.check_output(["openssl", "pkey", "-pubin", "-in", pub, "-outform", "DER"])
        return key, pub, digest(der)

    def verify(self, public=None, signer=None, pin=None):
        return successor_release.verify(*self.assets, self.pub if public is None else public,
                                        self.signer if signer is None else signer,
                                        self.pin if pin is None else pin, self.receipt, self.signature)

    def test_signed_bytes_and_report(self):
        # An independent verifier consumes exactly the published receipt file.
        subprocess.run(["openssl", "dgst", "-sha256", "-verify", self.pub,
                        "-signature", self.signature, self.receipt], check=True, capture_output=True)
        result = self.verify()
        for report in (self.report, result):
            self.assertEqual(report["signed_release_sha256"], self.pin)
            self.assertEqual(report["release_signer_spki_der_sha256"], self.signer)
            self.assertEqual(report["artifacts"], inspect_fixture(*self.assets))
            self.assertTrue(report["scope"])
        self.assertGreaterEqual(self.inspect.call_count, 2)

    def test_independent_receipt_and_spki_selections(self):
        for selection in ({"pin": "0" * 64}, {"signer": "0" * 64},
                          {"signer": digest(self.pub.read_bytes())}):
            with self.subTest(selection=selection), self.assertRaises(ValueError):
                self.verify(**selection)

    def test_changed_artifact_bytes_under_unchanged_receipt(self):
        for asset in self.assets:
            with self.subTest(asset=asset.name):
                before = asset.read_bytes()
                asset.write_bytes(bytes([before[0] ^ 1]) + before[1:])
                try:
                    with self.assertRaises(ValueError):
                        self.verify()
                finally:
                    asset.write_bytes(before)

    def test_signature_from_another_key(self):
        impostor, _, _ = self.keypair("impostor")
        subprocess.run(["openssl", "dgst", "-sha256", "-sign", impostor, "-out", self.signature,
                        self.receipt], check=True, capture_output=True)
        with self.assertRaises(ValueError):
            self.verify()

    def test_fully_resigned_substitution_with_original_signer_pin(self):
        impostor, other_public, other_signer = self.keypair("other")
        receipt = self.root / "other.json"
        signature = self.root / "other.sig"
        successor_release.approve(*self.assets, impostor, receipt, signature)
        new_pin = digest(receipt.read_bytes())
        successor_release.verify(*self.assets, other_public, other_signer, new_pin, receipt, signature)
        with self.assertRaises(ValueError):
            successor_release.verify(*self.assets, other_public, self.signer, new_pin, receipt, signature)

    def test_receipt_bytes_change_even_with_recomputed_pin(self):
        self.receipt.write_bytes(self.receipt.read_bytes() + b" ")
        with self.assertRaises(ValueError):
            self.verify(pin=digest(self.receipt.read_bytes()))

    def test_signed_statement_must_identify_the_expected_profile(self):
        original = self.receipt.read_bytes()
        for field, value in (("scope", "unrelated/test"), ("reference_sha256", {}),
                             ("release_signer_spki_der_sha256", "0" * 64)):
            with self.subTest(field=field):
                message = json.loads(original)
                message[field] = value
                raw = (json.dumps(message, sort_keys=True, separators=(",", ":")) + "\n").encode()
                self.receipt.write_bytes(raw)
                subprocess.run(["openssl", "dgst", "-sha256", "-sign", self.key, "-out", self.signature,
                                self.receipt], check=True, capture_output=True)
                with self.assertRaises(ValueError):
                    self.verify(pin=digest(raw))

    def test_service_architecture_is_selected_independently_of_signed_message(self):
        import x86_inputs
        with patch.object(x86_inputs, "inspect", side_effect=inspect_fixture):
            receipt = self.root / "x86.json"
            signature = self.root / "x86.sig"
            result = successor_release.approve(*self.assets, self.key, receipt, signature, "x86_64")
            pin = digest(receipt.read_bytes())
            self.assertEqual(result, successor_release.verify(*self.assets, self.pub, self.signer, pin,
                                                             receipt, signature, "x86_64"))
            with self.assertRaises(ValueError):
                successor_release.verify(*self.assets, self.pub, self.signer, pin, receipt, signature)
            with self.assertRaises(ValueError):
                successor_release.verify(*self.assets, self.pub, self.signer, self.pin,
                                         self.receipt, self.signature, "x86_64")

    def test_preexisting_receipt_is_preserved_and_new_signature_rolled_back(self):
        original = self.receipt.read_bytes()
        new_signature = self.root / "unpublished.sig"
        with self.assertRaises(FileExistsError):
            successor_release.approve(*self.assets, self.key, self.receipt, new_signature)
        self.assertEqual(self.receipt.read_bytes(), original)
        self.assertFalse(new_signature.exists())
        self.verify()

    def test_valid_new_receipt_cannot_replace_original_selection(self):
        self.assets[0].write_bytes(b"Synthetic second image")
        receipt = self.root / "second.json"
        signature = self.root / "second.sig"
        successor_release.approve(*self.assets, self.key, receipt, signature)
        new_pin = digest(receipt.read_bytes())
        self.assertNotEqual(new_pin, self.pin)
        successor_release.verify(*self.assets, self.pub, self.signer, new_pin, receipt, signature)
        with self.assertRaises(ValueError):
            successor_release.verify(*self.assets, self.pub, self.signer, self.pin, receipt, signature)


if __name__ == "__main__":
    unittest.main()
