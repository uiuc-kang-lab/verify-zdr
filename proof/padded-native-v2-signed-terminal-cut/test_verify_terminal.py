"""Exercise original terminal frontiers with archive-derived data and ephemeral keys."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

import verify_terminal as terminal

SIBLING = terminal.PROOF / "padded-native-v2-signed-return-cut"
sys.path.insert(0, str(SIBLING))
try:
    FIXTURE = runpy.run_path(str(SIBLING / "test_verified.py"))
finally:
    sys.path.remove(str(SIBLING))


class VerifiedTerminal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        FIXTURE["VerifiedReturn"].setUpClass.__func__(cls)
        script = """
import json, runpy, sys
source = runpy.run_path(sys.argv[1])
fixtures = {}
for ended, last in (("failed", -1), ("timeout", 1), ("interrupted", 1)):
    socket, capture, _ = source["fixture"](source["FIRST"] + last, terminal=ended)
    fixtures[ended] = (socket.hex(), capture)
print(json.dumps(fixtures))
"""
        test = terminal.SERIAL["RETURN_PROJECTION"].with_name("test_project.py")
        cls.cuts = json.loads(subprocess.check_output([sys.executable, "-B", "-c", script, str(test)]))

    def stopped(self, ending):
        directory = tempfile.TemporaryDirectory(prefix="signed-terminal-")
        self.addCleanup(directory.cleanup)
        work = Path(directory.name)
        sockets, capture = json.loads(json.dumps(self.cuts[ending]))
        identities = dict(self.identities)
        address, launch = identities["address"], identities["launch_id"]
        launcher = terminal.SERIAL["BASE"]["launcher"]
        capture.update(address=address, launch_id=launch, client_sha256=launcher.CLIENT,
                       policy_sha256=launcher.POLICY, profile_sha256=terminal.SERIAL["capture_sources"]())
        capture["serial"].update(address=address, epoch=launch)
        callback = capture["serial"]["returned"][-1]
        current = {name: callback[name] for name in terminal.PROJECT["REQUEST_FIELDS"]}
        current["address"] = address
        inputs = dict(identities, serial_capture=work / "capture.json", socket_returns=work / "socket.json",
                      installation_signature=work / "installation.sig", challenge=capture["challenge"])
        inputs["serial_capture"].write_bytes(terminal.SERIAL["GATE"].canonical(capture))
        inputs["socket_returns"].write_bytes(bytes.fromhex(sockets))
        sign = FIXTURE["sign"]
        sign(self.operator, terminal.SERIAL["installation"](**identities), inputs["installation_signature"])
        endorsement = terminal.SERIAL["qualify"](**inputs)
        inputs["observer_signature"] = work / "observer.sig"
        sign(self.observer, endorsement, inputs["observer_signature"])
        offset, have = (0, 0) if ending == "failed" else (4, 52736)
        ticket = {"socket": address, "phase": 4, "offset": offset,
                  "budget": terminal.SOURCE["RESPONSE_BYTES"] if offset else 4}
        return dict(inputs, current_request=current, current_lane={"ticket": ticket, "have": have, "closed": False})

    def test_three_terminal_outcomes_preserve_exact_original_prefix(self):
        for ending in ("failed", "timeout", "interrupted"):
            with self.subTest(ending=ending):
                inputs = self.stopped(ending)
                received = terminal.verified_terminal(**inputs)
                self.assertEqual(received["terminal"], ending)
                self.assertEqual(received["visibility"], "requires_independent_qualification")
                self.assertEqual(received["request"]["ordinal"], inputs["current_request"]["ordinal"])
                reached = received["model_lane"]["ticket"]["offset"] + received["model_lane"]["have"]
                self.assertEqual(received["reached_prefix_hex"], self.frame[:reached].hex())
                self.assertNotIn("returned", received)
                self.assertNotIn("entry_ns", received)

    def test_crossed_operation_and_reached_lane_fail(self):
        inputs = self.stopped("timeout")
        current = dict(inputs["current_request"], ordinal=inputs["current_request"]["ordinal"] - 1)
        with self.assertRaisesRegex(ValueError, "another terminal receive"):
            terminal.verified_terminal(**dict(inputs, current_request=current))
        lane = dict(inputs["current_lane"], have=8)
        with self.assertRaisesRegex(ValueError, "differs from the signed failed receive frontier"):
            terminal.verified_terminal(**dict(inputs, current_lane=lane))

    def test_observer_signature_required(self):
        inputs = self.stopped("interrupted")
        inputs["observer_signature"].write_bytes(b"not a signed statement")
        with self.assertRaisesRegex(ValueError, "signature"):
            terminal.verified_terminal(**inputs)
        with self.assertRaisesRegex(ValueError, "independent observer endorsement"):
            terminal.verified_terminal(**dict(inputs, observer_signature=None))


if __name__ == "__main__":
    unittest.main()
