"""Failure-path checks for the upstream proof replay runner."""

import json
import io
import os
from pathlib import Path
import sys
import tempfile
import tarfile
import time
import unittest
from unittest import mock

import check


class SourceIntegrityTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="zdr-curve-source-test-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()

    def fixture(self, key="s2n_bignum"):
        item = dict(check.LOCK[key])
        archive = self.root / item["archive"]
        with tarfile.open(archive, "w:gz") as tf:
            for directory in (item["directory"], item["directory"] + "/Library"):
                entry = tarfile.TarInfo(directory)
                entry.type = tarfile.DIRTYPE
                tf.addfile(entry)
            entry = tarfile.TarInfo(item["directory"] + "/Library/Proof.ml")
            contents = b"let fixture = true;;\n"
            entry.size = len(contents)
            tf.addfile(entry, io.BytesIO(contents))
        item["sha256"] = check.digest(archive)
        evidence = {}
        destination = check.sources(self.root, item, False, evidence)
        self.assertIn("Library/Proof.ml", evidence["source_sha256"])
        return item, destination

    def test_cached_source_and_unexpected_hol_shadow_rejected(self):
        item, destination = self.fixture()
        for relative in ("EC/x25519.ml", "hol_lib.cmxa"):
            path = destination / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("unreviewed shadow input")
            with self.subTest(relative=relative), self.assertRaisesRegex(RuntimeError, "Unexpected file or directory"):
                check.sources(self.root, item, False)
            path.unlink()
            if path.parent != destination:
                path.parent.rmdir()
        (destination / "Library/Proof.ml").write_text("changed original")
        with self.assertRaisesRegex(RuntimeError, "Pinned source changed"):
            check.sources(self.root, item, False)

    def test_exact_generated_paths_are_recorded_but_other_products_rejected(self):
        item, destination = self.fixture("hol_light")
        product = destination / "hol_lib.cmxa"
        product.write_bytes(b"cached product to be rebuilt")
        evidence = {}
        check.sources(self.root, item, False, evidence)
        self.assertEqual(evidence["generated_sha256"], {"hol_lib.cmxa": check.digest(product)})
        (destination / "unreviewed.cmxa").write_bytes(b"not an approved output")
        with self.assertRaisesRegex(RuntimeError, "Unexpected file or directory"):
            check.sources(self.root, item, False)

    def test_generated_file_cannot_be_symlink(self):
        item, destination = self.fixture("hol_light")
        external = self.root / "outside"
        external.write_bytes(b"untrusted native module")
        (destination / "hol_lib.cmxa").symlink_to(external)
        with self.assertRaisesRegex(RuntimeError, "Unexpected file or directory"):
            check.sources(self.root, item, False)

    def test_cached_root_and_source_ancestors_cannot_redirect_validation(self):
        item, destination = self.fixture()
        outside = self.root / "outside"
        (destination / "Library").rename(outside)
        (destination / "Library").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "directory changed|escapes its root"):
            check.sources(self.root, item, False)
        (destination / "Library").unlink()
        outside.rename(destination / "Library")
        destination.rename(outside)
        destination.symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "source root is a symlink"):
            check.sources(self.root, item, False)

    def test_receipt_rejects_checker_and_source_inventory_drift(self):
        item, _ = self.fixture()
        evidence = {}
        check.sources(self.root, item, False, evidence)
        before = {"s2n_bignum": evidence}
        record = {"checker_sha256": check.digest(Path(check.__file__)),
                  "lock_sha256": check.digest(check.HERE / "lock.json")}
        check.unchanged_inputs(record, before, before)
        with self.assertRaisesRegex(RuntimeError, "checker or lock changed"):
            check.unchanged_inputs(dict(record, checker_sha256="0" * 64), before, before)
        changed = dict(evidence, source_sha256={})
        with self.assertRaisesRegex(RuntimeError, "source inventory changed"):
            check.unchanged_inputs(record, before, {"s2n_bignum": changed})


class ReplayFailureTests(unittest.TestCase):
    def test_timeout_stops_term_resistant_descendant(self):
        with tempfile.TemporaryDirectory(prefix="zdr-curve-timeout-") as directory:
            root = Path(directory)
            child_started = root / "started"
            survived = root / "survived"
            code = """
import os, signal, sys, time
from pathlib import Path
if os.fork() == 0:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    Path(sys.argv[1]).write_text('started')
    time.sleep(1.5)
    Path(sys.argv[2]).write_text('survived')
else:
    os.wait()
"""
            with self.assertRaisesRegex(RuntimeError, "timed out"):
                check.run([sys.executable, "-c", code, str(child_started), str(survived)],
                          root, os.environ.copy(), root / "step.log", 0.5)
            self.assertTrue(child_started.exists())
            time.sleep(1.1)
            self.assertFalse(survived.exists(), "proof descendant survived timeout cleanup")

    def test_timeout_leaves_failed_receipt(self):
        with tempfile.TemporaryDirectory(prefix="zdr-curve-receipt-") as directory:
            root = Path(directory)
            real_run = check.run

            def timeout_step(command, cwd, env, log, timeout):
                real_run([sys.executable, "-c", "import time; time.sleep(30)"],
                         root, env, log, 0.05)

            with mock.patch.object(sys, "argv", ["check.py", "--tools", str(root),
                                                  "--output", str(root)]), \
                    mock.patch.object(check, "sources", return_value=root), \
                    mock.patch.object(check.shutil, "which", return_value=sys.executable), \
                    mock.patch.object(check, "run", side_effect=timeout_step):
                self.assertEqual(check.main(), 1)
            receipt = json.loads((root / "receipt.json").read_text())
            self.assertFalse(receipt["passed"])
            self.assertIn("timed out", receipt["failure"])
            self.assertNotIn("theorems", receipt)


if __name__ == "__main__":
    unittest.main()
