import importlib.util
import json
import os
import shutil
import subprocess
from pathlib import Path
import struct
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
PROBE = HERE / "worker-runtime-census"


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


class RuntimeCensus(unittest.TestCase):
    def test_report_scope_and_legacy_rejection(self):
        stage = module("runtime_staging", PROBE / "stage_worker_runtime.py").stage
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            stage(root)
            sys.path.insert(0, directory)
            try:
                host = module("worker_host", root / "runtime_host.py")
            finally:
                sys.path.remove(directory)
            inner = bytearray(4112)
            inner[:8] = b"WRC1\x00\x01\x00\x02"
            inner[8:16] = bytes([255]*4 + [11, 4, 127, 3])
            inner[16:24] = bytes([1,66,8,1,0,0,1,2])
            def report():
                return b"V3WR0001\x00" + struct.pack(">I", len(inner)) + inner
            self.assertTrue(host.inventory(report())["runtime"]["matches_sampled_evex_fields"])
            for index, value in ((12, 4), (13, 2), (14, 63), (15, 1)):
                old = inner[index]
                inner[index] = value
                self.assertFalse(host.inventory(report())["runtime"]["matches_sampled_evex_fields"])
                inner[index] = old
            for index, value in ((5, 0), (12, 12), (13, 5), (14, 128), (15, 4), (24, 1)):
                old = inner[index]
                inner[index] = value
                with self.assertRaises(ValueError):
                    host.inventory(report())
                inner[index] = old
            for arm in ("admitted", "refused"):
                reply = (HERE / "startup-census-fixture" / arm / "reply.bin").read_bytes()
                with self.assertRaises(ValueError):
                    host.inventory(host.unpack(reply))

    @unittest.skipUnless(os.getenv("V3_CENSUS_VERIFIER") and os.getenv("V3_OFFER_VERIFIER"),
                         "set both enrolled verifiers for the original signed syscall evidence")
    def test_signed_main_registration(self):
        import startup_census as census
        archive = HERE / "startup-census-fixture"
        arms = census.verify_pair(archive, Path(os.environ["V3_CENSUS_VERIFIER"]), Path(os.environ["V3_OFFER_VERIFIER"]))
        for arm in arms:
            inner = census.unpack((archive / arm / "reply.bin").read_bytes())[13:]
            n = int.from_bytes(inner[6:8], "big")
            rows = list(struct.iter_unpack(">HBB", inner[16:16+4*n]))
            self.assertEqual([(i, r) for i, r in enumerate(rows) if r[0] in (334, 131, 435, 56)],
                             [(6, (334,0,1)), (23, (131,0,1)), (26, (131,0,1))])

    @unittest.skipUnless(os.getenv("V3_WORKER_CENSUS_VERIFIER") and os.getenv("V3_OFFER_VERIFIER"),
                         "set both enrolled verifiers for the signed runtime census")
    def test_signed_worker_classes(self):
        stage = module("runtime_staging", PROBE / "stage_worker_runtime.py").stage
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            stage(root)
            sys.path.insert(0, directory)
            try:
                host = module("worker_host", root / "runtime_host.py")
            finally:
                sys.path.remove(directory)
            archive = PROBE / "fixture"
            arms = host.verify_pair(archive, Path(os.environ["V3_WORKER_CENSUS_VERIFIER"]),
                                    Path(os.environ["V3_OFFER_VERIFIER"]))
            for selector, label in enumerate(("admitted", "refused")):
                actual = arms[label]
                self.assertEqual(json.loads(json.dumps(actual)), json.loads((archive / label / "replay.json").read_text()))
                self.assertEqual(actual["selector"], selector)
                self.assertEqual(actual["public_challenge"], (archive / label / "request.hex").read_text().strip())
                self.assertEqual(actual["inventory"]["events"], 74)
            first, second = (arms[label]["inventory"]["runtime"] for label in ("admitted", "refused"))
            self.assertEqual(arms["admitted"]["report_sha256"], arms["refused"]["report_sha256"])
            self.assertEqual(first, second)
            self.assertEqual((first["mempcpy"], first["strchrnul"]), ("evex_erms", "evex"))
            self.assertTrue(first["matches_sampled_evex_fields"])
            changed = root / "changed"
            shutil.copytree(archive / "admitted", changed)
            reply = bytearray((changed / "reply.bin").read_bytes())
            self.assertEqual(reply[4+13+12], 11)
            reply[4+13+12] = 1
            self.assertEqual(host.inventory(host.unpack(reply))["runtime"]["mempcpy"], "sse2")
            (changed / "reply.bin").write_bytes(reply)
            with self.assertRaises(subprocess.CalledProcessError):
                host.verify(changed, Path(os.environ["V3_WORKER_CENSUS_VERIFIER"]),
                            Path(os.environ["V3_OFFER_VERIFIER"]))
