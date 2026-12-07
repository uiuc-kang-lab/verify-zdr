"""Package an archive-derived route under real ephemeral detached signatures."""
import json
from pathlib import Path
import runpy
import stat
import sys
import tempfile
import unittest

import pack


class RoutePackage(unittest.TestCase):
    def test_verified_private_package_and_rejections(self):
        release_dir = pack.PROOF / "padded-v2-serial-release-bound"
        sys.path.insert(0, str(release_dir))
        try:
            tests = runpy.run_path(str(release_dir / "test_check.py"))
        finally:
            sys.path.remove(str(release_dir))
        case = tests["ReleaseBound"]("runTest")
        self.addCleanup(case.doCleanups)
        case.setUp()
        route, _, _, _, _, expected, *_ = case.routed_witness_fixture()
        manifest = case.directory / "protected-sources.json"
        source = {"enrollment": route["enrollment"], "files": route["files"].copy()}
        source["files"]["launch"] = str(case.directory / source["files"]["launch"])

        with tempfile.TemporaryDirectory(prefix="private-route-package-") as directory:
            root = Path(directory)
            output = root / "verified-route"
            manifest.write_bytes(pack.PRICING.canonical(source))
            digest = pack.pack(manifest, output)
            self.assertEqual(digest, pack.PRICING.digest(pack.PRICING.canonical(route)))
            self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o700)
            self.assertEqual(set(entry.name for entry in output.iterdir()), set(route["files"].values()) | {digest})
            for entry in output.iterdir():
                self.assertEqual(stat.S_IMODE(entry.stat().st_mode), 0o600)
                self.assertEqual(pack.PRICING.digest(entry.read_bytes()), entry.name)
            replayed = pack.ROUTE["verify"](json.loads((output / digest).read_bytes()), output,
                                            pack.PRICING, pack.REGULAR_FILE)
            self.assertEqual({"request_sha256": digest, **replayed}, expected)

            with self.assertRaises(FileExistsError):
                pack.pack(manifest, output)
            self.assertEqual((output / digest).read_bytes(), pack.PRICING.canonical(route))
            self.assertEqual(tuple(root.iterdir()), (output,))

            empty = root / "existing-empty"
            empty.mkdir(mode=0o700)
            with self.assertRaises(FileExistsError):
                pack.pack(manifest, empty)
            self.assertEqual(list(empty.iterdir()), [])

            def check_rejected(files, error, reason):
                broken = root / "must-not-publish"
                manifest.write_bytes(pack.PRICING.canonical({**source, "files": files}))
                with self.assertRaisesRegex(error, reason):
                    pack.pack(manifest, broken)
                self.assertFalse(broken.exists())
                self.assertEqual(set(root.iterdir()), {output, empty})

            missing = {key: value for key, value in source["files"].items() if key != "retirement_signature"}
            check_rejected(missing, ValueError, "requires exact route sources")
            wrong_claim = {**source["files"], "launch_claim": case.put(b"{}")}
            check_rejected(wrong_claim, ValueError, "lease does not bind")
            wrong_signature = {**source["files"], "readiness_signature": source["files"]["retirement_signature"]}
            check_rejected(wrong_signature, ValueError, "signature")
            symlink = case.directory / "indirection"
            symlink.symlink_to(case.directory / route["files"]["launch"])
            check_rejected({**source["files"], "launch": str(symlink)}, OSError, "Too many levels")

            other = root / "not-private"
            other.mkdir()
            other.chmod(0o755)
            manifest.write_bytes(pack.PRICING.canonical(source))
            with self.assertRaisesRegex(ValueError, "only to its trusted owner"):
                pack.pack(manifest, other / "verified-route")
            self.assertEqual(list(other.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
