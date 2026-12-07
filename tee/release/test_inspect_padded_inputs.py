"""Check the unsigned manifest's layout and separation from the signed packaging gate."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import inspect_padded_inputs as padded


class PaddedInputsTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.image = self.root / "image"
        self.image.mkdir()
        (self.image / "service").write_bytes(b"fixture service")
        (self.image / "model.bf16").write_bytes(b"fixture model")
        self.artifacts = {k: padded.gate.record(self.image / n) for k, n in
                          [("nitro-service", "service"), ("model.bf16", "model.bf16")]}
        self.manifest = padded.manifest(self.artifacts, "11" * 32)
        (self.image / "deployment.json").write_bytes(padded.pretty(self.manifest))
        shutil.copyfile(padded.ROOT / "models/LICENSE-QWEN", self.image / "MODEL-LICENSE")
        shutil.copyfile(padded.ROOT / "tee/nitro/deploy/Dockerfile", self.image / "Dockerfile")

    def test_image_checks_each_payload_and_manifest_encoding(self):
        padded.check_image(self.image, self.artifacts, self.manifest)
        for name in ("service", "model.bf16", "deployment.json", "Dockerfile", "MODEL-LICENSE"):
            path = self.image / name
            original = path.read_bytes()
            with self.subTest(name=name):
                path.write_bytes(original + b" ")
                with self.assertRaises(ValueError):
                    padded.check_image(self.image, self.artifacts, self.manifest)
                path.write_bytes(original)

    def test_unsigned_output_has_no_approval_and_cannot_overwrite(self):
        output = self.root / "unsigned"
        result = {"kind": "unsigned-input-test", "manifest": self.manifest}
        padded.write_unsigned(output, result)
        self.assertEqual({x.name for x in output.iterdir()}, {"deployment.json", "input-inspection.json"})
        self.assertEqual(json.loads((output / "input-inspection.json").read_bytes()), result)
        self.assertEqual((output / "deployment.json").read_bytes(), padded.pretty(self.manifest))
        changed = copy.deepcopy(result)
        changed["manifest"]["executable_sha256"] = "00" * 32
        with self.assertRaises(FileExistsError):
            padded.write_unsigned(output, changed)
        self.assertEqual(json.loads((output / "deployment.json").read_bytes()), self.manifest)
        packager = padded.module("unsigned_packager_test", "tee/nitro/deploy/package.py")
        with self.assertRaisesRegex(ValueError, "signed release receipt"):
            packager.prepare(self.image / "service", self.image / "model.bf16", output,
                             receipt=output / "input-inspection.json")


if __name__ == "__main__":
    unittest.main()
