"""Exercise the selected native client up to its public challenge on loopback."""
import lzma
from pathlib import Path
import platform
import socket
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import run_padded_v2 as profile


class SelectedProfile(unittest.TestCase):
    def test_refuses_other_architectures_before_accessing_inputs(self):
        with patch.object(profile.platform, "machine", return_value="aarch64"), \
                patch.object(profile, "verify_signature") as verify:
            with self.assertRaisesRegex(ValueError, "requires a native x86_64 client"):
                profile.launch(Path("client"), Path("policy"), Path("key"), "127.0.0.1:1", "2")
            verify.assert_not_called()

    @unittest.skipUnless(platform.machine() == "x86_64", "requires the native x86_64 client")
    def test_public_launch_and_refusals(self):
        archive = Path(__file__).resolve().parents[2] / "proof/padded-x86-nitro"
        with tempfile.TemporaryDirectory() as root:
            work = Path(root)
            policy = work / "policy.json"
            approved = (archive / "native-client-session/policy.json").read_bytes()
            policy.write_bytes(approved)
            client = work / "client"
            client.write_bytes(lzma.decompress((archive / "nitro-client-x86.xz").read_bytes()))
            private = work / "private"
            public = work / "public"

            def openssl(*args):
                subprocess.run(["openssl", *args], check=True, capture_output=True)

            def sign():
                openssl("dgst", "-sha256", "-sign", private, "-out", str(policy) + ".sig", policy)

            openssl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", private)
            openssl("pkey", "-in", private, "-pubout", "-out", public)
            sign()
            with socket.socket() as server, tempfile.TemporaryFile() as prompt:
                prompt.write(b"private test input")
                prompt.seek(0)
                server.bind(("127.0.0.1", 0))
                server.listen()
                server.settimeout(10)
                cmd = [sys.executable, profile.__file__, client, policy, public,
                       f"127.0.0.1:{server.getsockname()[1]}", "2"]
                with subprocess.Popen(cmd, stdin=prompt, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
                    try:
                        conn, _ = server.accept()
                        with conn, conn.makefile("rb") as wire:
                            conn.settimeout(10)
                            self.assertEqual(wire.read(4), (32).to_bytes(4, "big"))
                            self.assertEqual(len(wire.read(32)), 32)
                        self.assertNotEqual(proc.wait(timeout=10), 0)
                    finally:
                        proc.kill()
                self.assertEqual(prompt.tell(), 0)

                def refused(reason):
                    result = subprocess.run(cmd, stdin=prompt, capture_output=True, timeout=10)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stderr.decode())
                    self.assertEqual(prompt.tell(), 0)

                policy.write_bytes(approved + b" ")
                refused("signature does not match")
                sign()
                refused("policy outside")
                policy.write_bytes(approved)
                sign()
                client.write_bytes(b"substitute")
                refused("client outside")


if __name__ == "__main__":
    unittest.main()
