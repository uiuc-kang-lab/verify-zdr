"""Exercise native timing export using the existing independently signed route fixture."""
import json
from pathlib import Path
import runpy
import stat
import sys
import tempfile
import unittest

import materialize as materializer


class NativeReturnMaterialization(unittest.TestCase):
    def release_fixture(self):
        release = materializer.RELEASE
        sys.path.insert(0, str(release))
        try:
            tests = runpy.run_path(str(release / "test_check.py"))
        finally:
            sys.path.remove(str(release))
        case = tests["ReleaseBound"]("runTest")
        self.addCleanup(case.doCleanups)
        case.setUp()
        return case

    def test_header_selection_requires_the_original_route(self):
        case = self.release_fixture()
        replay, original, canonical, *_ = case.native_cut_fixture("returned_response", public_header=True)
        selection = {key: replay[key] for key in ("route_witness_sha256", "current_request", "current_lane")}
        selection["format"] = materializer.NATIVE["HEADER_FORMAT"]
        pin = selection["route_witness_sha256"]
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "header"
            with self.assertRaisesRegex(ValueError, "requires the original route"):
                materializer.materialize(case.directory, pin, output,
                                         header_selection={**selection, "route_witness_sha256": "0" * 64})
            self.assertFalse(output.exists())
            draft = materializer.materialize(case.directory, pin, output, header_selection=selection)
            sample = json.loads((output / draft).read_bytes())["unsigned_sample"]
            self.assertEqual(json.loads((output / sample["native_return_sha256"]).read_bytes()), selection)
            self.assertEqual((output / sample["observation_sha256"]).read_bytes(), canonical(original))

    def test_exports_the_verified_signed_return_and_preserves_atomic_failure(self):
        case = self.release_fixture()
        replay, original, canonical, *_ = case.native_cut_fixture("returned_response")
        source = case.directory
        route_pin = replay["route_witness_sha256"]
        route_bytes = (source / route_pin).read_bytes()
        route = json.loads(route_bytes)

        with tempfile.TemporaryDirectory(prefix="native-return-materialization-test-") as directory:
            root = Path(directory)
            output = root / "verified"
            report_pin = materializer.materialize(source, route_pin, output)
            pricing = materializer.PRICING
            report = json.loads((output / report_pin).read_bytes())
            self.assertEqual(report["format"], materializer.FORMAT)
            self.assertEqual(report["route_witness_sha256"], route_pin)
            sample = report["unsigned_sample"]
            descriptor_pin = sample["native_return_sha256"]
            descriptor = json.loads((output / descriptor_pin).read_bytes())
            self.assertEqual(descriptor, {"format": materializer.NATIVE["FORMAT"],
                                         **{key: replay[key] for key in
                                            ("route_witness_sha256", "current_request", "current_lane")}})
            self.assertEqual((output / sample["observation_sha256"]).read_bytes(), canonical(original))
            checked = materializer.NATIVE["verify"](descriptor, output, pricing, materializer.REGULAR_FILE)
            self.assertEqual(report["public_sha256"], checked["public_sha256"])
            self.assertEqual(report["ticket"], checked["ticket"])
            self.assertEqual({key: sample[key] for key in materializer.TIMING["SAMPLE_FIELDS"]},
                             {key: checked[key] for key in materializer.TIMING["SAMPLE_FIELDS"]})
            self.assertIsNone(sample["pending_reply_sha256"])
            self.assertLessEqual(sample["earliest_ns"], sample["returned_ns"])
            self.assertEqual(sample["returned_ns"], sample["latest_ns"])
            self.assertLessEqual(sample["latest_ns"], sample["sample_ns"])
            generated = {report_pin, descriptor_pin, report["public_sha256"], sample["observation_sha256"],
                         sample["clock_sha256"], sample["done_reply_sha256"]}
            self.assertEqual(set(path.name for path in output.iterdir()),
                             generated | {route_pin, *route["files"].values()})
            self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o700)
            for path in output.iterdir():
                self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)
                self.assertEqual(pricing.digest(path.read_bytes()), path.name)

            with self.assertRaises(FileExistsError):
                materializer.materialize(source, route_pin, output)
            self.assertEqual(pricing.digest((output / report_pin).read_bytes()), report_pin)

            broken = root / "broken"
            wrong_signature = {**route["files"], "observer_signature": route["files"]["installation_signature"]}
            wrong_route = case.put(pricing.canonical({**route, "files": wrong_signature}))
            with self.assertRaisesRegex(ValueError, "signature does not match"):
                materializer.materialize(source, wrong_route, broken)
            unsealed = {key: pin for key, pin in route["files"].items()
                        if key not in ("authorized_return", "response_frame")}
            unsealed_route = case.put(pricing.canonical({**route, "files": unsealed}))
            with self.assertRaisesRegex(ValueError, "needs a committed return"):
                materializer.materialize(source, unsealed_route, broken)
            route_file = source / route["files"]["response_frame"]
            route_file.write_bytes(route_file.read_bytes()[:-1])
            with self.assertRaisesRegex(ValueError, "differs from its selected bytes"):
                materializer.materialize(source, route_pin, broken)
            self.assertEqual(list(root.iterdir()), [output])


if __name__ == "__main__":
    unittest.main()
