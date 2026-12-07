"""Verify the direct return seam with derived archives and real ephemeral signatures."""
import json
import lzma
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile
import unittest

from verified import QUALIFIER, SERIAL, SOURCE, verified_cut

sys.path.insert(0, str(QUALIFIER.parent))
try:
    HELPERS = runpy.run_path(str(QUALIFIER.with_name("test_qualify.py")))
finally:
    sys.path.remove(str(QUALIFIER.parent))

ARCHIVE = HELPERS["ARCHIVE"]
GATE = SERIAL["GATE"]
sha = SERIAL["BASE"]["sha"]
sign = HELPERS["sign"]


class VerifiedReturn(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        keys = tempfile.TemporaryDirectory(prefix="signed-return-keys-")
        cls.addClassCleanup(keys.cleanup)
        directory = Path(keys.name)
        cls.operator, op, op_pin = HELPERS["key"](directory, "operator")
        cls.observer, obs, obs_pin = HELPERS["key"](directory, "observer")
        policy = directory / "policy.json"
        policy.write_bytes((ARCHIVE / "policy.json").read_bytes())
        sign(cls.operator, policy.read_bytes(), policy.with_suffix(".json.sig"))
        client = directory / "client"
        client.write_bytes(lzma.decompress((ARCHIVE.parent / "nitro-client-x86.xz").read_bytes()))
        cls.identities = dict(client=client, policy=policy, operator_key=op, observer_key=obs,
                              expected_operator_spki=op_pin, expected_observer_spki=obs_pin,
                              address=9, launch_id="derived-signed-return-fixture", port=8010)
        fixture_code = """
import json, runpy, sys
s = runpy.run_path(sys.argv[1])
cases = []
for ordinal, eof in ((s["FIRST"], False), (s["FIRST"] + 2, True)):
    sockets, capture, request = s["fixture"](ordinal, eof=eof)
    cases.append([sockets.hex(), capture, request])
print(json.dumps([cases, s["FRAME"].hex()]))
"""
        fixtures = subprocess.check_output([sys.executable, "-B", "-c", fixture_code,
                                           str(SERIAL["RETURN_PROJECTION"].with_name("test_project.py"))])
        cls.cases, frame = json.loads(fixtures)
        cls.frame = bytes.fromhex(frame)

    def fixture(self, eof=False):
        work = tempfile.TemporaryDirectory(prefix="signed-return-case-")
        self.addCleanup(work.cleanup)
        directory = Path(work.name)
        identities = dict(self.identities)
        sockets, capture, request = json.loads(json.dumps(self.cases[int(eof)]))
        address, launch_id = identities["address"], identities["launch_id"]
        launcher = SERIAL["BASE"]["launcher"]
        capture.update(address=address, launch_id=launch_id, client_sha256=launcher.CLIENT,
                       policy_sha256=launcher.POLICY, profile_sha256=SERIAL["capture_sources"]())
        capture["serial"].update(address=address, epoch=launch_id)
        request["address"] = address
        files = dict(socket_returns=bytes.fromhex(sockets), serial_capture=GATE.canonical(capture),
                     authorized_return=GATE.canonical(request), response_frame=self.frame)
        for name, data in files.items():
            identities[name] = directory / name
            identities[name].write_bytes(data)
        identities["challenge"] = capture["challenge"]
        identities["installation_signature"] = directory / "installation.sig"
        release = {name: identities[name] for name in self.identities}
        sign(self.operator, SERIAL["installation"](**release), identities["installation_signature"])
        payload = SERIAL["qualify"](**identities)
        identities["observer_signature"] = directory / "observer.sig"
        sign(self.observer, payload, identities["observer_signature"])
        lane = {"ticket": {"socket": address, "phase": 4, "offset": 4 if eof else 0,
                           "budget": SOURCE["RESPONSE_BYTES"] if eof else 4},
                "have": 52736 if eof else 0, "closed": False}
        return dict(identities, current_request=request, current_lane=lane), payload, capture

    def test_signed_header_keeps_exact_samples_and_original_ticket(self):
        inputs, payload, capture = self.fixture()
        row = verified_cut(**inputs)
        observed = row["stopped"]["response"]
        self.assertEqual(row["statement_sha256"], sha(payload))
        signed = json.loads(payload)["stopped_evidence"]["returned_response"]
        self.assertEqual(observed["request"], {"address": inputs["address"],
                         "ordinal": inputs["current_request"]["ordinal"], "call": "RelayReceive", "demand": 4})
        self.assertEqual(observed["entry_ns"], signed["observation"]["entry_ns"])
        self.assertEqual(observed["sample_ns"], capture["stop_before_ns"])
        self.assertEqual(observed["returned"], signed["observation"]["returned"])
        self.assertEqual(row["sealing_bracket_ns"], [capture["stop_before_ns"], capture["stop_after_ns"]])
        self.assertEqual(row["model_lane"]["before"], inputs["current_lane"])
        self.assertEqual(row["model_lane"]["after"]["have"], 4)
        self.assertEqual(row["physical"], {"cut": 0, "demand": 4, "kind": "bytes", "count": 4, "bytes": "0000f01e"})

    def test_signed_eof_has_a_return_and_closes_the_original_lane(self):
        inputs, _, _ = self.fixture(eof=True)
        row = verified_cut(**inputs)
        self.assertEqual(row["stopped"]["response"]["returned"]["bytes"], "")
        self.assertEqual(row["model_lane"]["after"]["have"], inputs["current_lane"]["have"])
        self.assertIs(row["model_lane"]["after"]["closed"], True)
        self.assertEqual(row["physical"]["kind"], "eof")
        self.assertEqual(row["physical"]["count"], 0)

    def test_rejects_crossed_action_lane_and_original_frame(self):
        inputs, _, _ = self.fixture()
        inputs["current_request"] = dict(inputs["current_request"], ordinal=inputs["current_request"]["ordinal"] + 1)
        with self.assertRaisesRegex(ValueError, "another original receive"):
            verified_cut(**inputs)
        inputs["current_request"] = json.loads(inputs["authorized_return"].read_bytes())
        inputs["current_lane"] = dict(inputs["current_lane"], have=1)
        with self.assertRaisesRegex(ValueError, "current lane differs"):
            verified_cut(**inputs)
        inputs["current_lane"]["have"] = 0
        changed = bytearray(self.frame)
        changed[-1] ^= 1
        inputs["response_frame"].write_bytes(changed)
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            verified_cut(**inputs)

    def test_requires_independent_signature(self):
        inputs, payload, _ = self.fixture()
        sign(self.operator, payload, inputs["observer_signature"])
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            verified_cut(**inputs)
        with self.assertRaisesRegex(ValueError, "independent signed nomination"):
            verified_cut(**dict(inputs, observer_signature=None))

    def test_cli_retains_protected_output(self):
        inputs, _, _ = self.fixture()
        directory = inputs["serial_capture"].parent
        output = directory / "result.json"
        args = [sys.executable, "-B", str(Path(__file__).with_name("verified.py"))]
        self.assertEqual(verified_cut(**inputs)["operation"], "verified_committed_return_cut")
        for name, value in dict(inputs, output=output).items():
            if name in ("current_request", "current_lane"):
                item = directory / name
                item.write_bytes(GATE.canonical(value))
                value = item
            args.extend(("--" + name.replace("_", "-"), str(value)))
        subprocess.run(args, capture_output=True, check=True)
        self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o600)
        self.assertEqual(json.loads(output.read_bytes())["operation"], "verified_committed_return_cut")


if __name__ == "__main__":
    unittest.main()
