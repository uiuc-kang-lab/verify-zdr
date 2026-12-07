"""Archived-derived source tests. No live serial capture or signature is asserted."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import sys
import unittest

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
SOURCE = runpy.run_path(str(HERE / "project.py"))
project = SOURCE["project"]
TCP = SOURCE["TCP"]
sys.path.insert(0, str(PROOF / "padded-native-v2-stop-capture"))
try:
    ARCHIVE = runpy.run_path(str(PROOF / "padded-native-v2-stop-capture/check.py"))
finally:
    sys.path.remove(str(PROOF / "padded-native-v2-stop-capture"))
RAW, PARTS, CHALLENGE, END = ARCHIVE["archived"]()
ADDRESS = ARCHIVE["ADDRESS"]
FIRST = END["request"]
NEXT_FRAME = END["response"] - 1
FRAME = b"".join(PARTS[FIRST:NEXT_FRAME])
LAUNCH = "derived-serial-return-fixture"
CLIENT = "12" * 32
POLICY = "34" * 32
PROFILE = {"fixture/serial.py": "56" * 32}


def encode(record):
    return (json.dumps(record, sort_keys=True) + "\n").encode()


def fixture(ordinal, *, eof=False, terminal=None):
    digest = hashlib.sha256(TCP.DOMAIN)
    rows = []
    committed = []
    for i, (logged, data) in enumerate(zip(RAW["calls"][:ordinal + 1], PARTS[:ordinal + 1], strict=True)):
        leg, method, demand, _, before, after = logged
        part = b"" if eof and i == ordinal else data
        rows.append([leg, method, demand, len(part), before, after])
        TCP.add_bytes(digest, leg, method, demand, part, before, after)
        committed.append({"ordinal": i, "leg": leg, "method": method, "demand": demand,
                          "transferred_hex": part.hex(), "ending": None})
    request = {k: v for k, v in committed[-1].items() if k not in ("ending", "transferred_hex")}
    request["address"] = ADDRESS
    ending = "stopped"
    pending = None
    if terminal is not None:
        leg, method, demand, *_ = RAW["calls"][ordinal + 1]
        callback = {"ordinal": ordinal + 1, "leg": leg, "method": method, "demand": demand}
        if terminal == "pending":
            pending = callback
        else:
            ending = terminal
            committed.append({**callback, "transferred_hex": None, "ending": terminal})
    socket_bytes = encode({"calls": rows, "calls_and_public_bytes_sha256": digest.hexdigest()})
    before_stop = rows[-1][5]
    capture = {
        "schema": SOURCE["SERIAL"]["SCHEMA"], "platform": "linux-x86_64", "clock": SOURCE["SERIAL"]["CLOCK"],
        "launch_id": LAUNCH, "address": ADDRESS, "challenge": CHALLENGE,
        "client_sha256": CLIENT, "policy_sha256": POLICY, "profile_sha256": PROFILE,
        "socket_returns_sha256": hashlib.sha256(socket_bytes).hexdigest(),
        "stop_before_ns": before_stop, "stop_after_ns": before_stop + 2,
        "observations": [],
        "ownership_checks": ["offer", "second"] if ordinal < NEXT_FRAME else ["offer", "second", "response"],
        "completed_fixture": False,
        "serial": {"epoch": LAUNCH, "address": ADDRESS, "returned": committed,
                   "outstanding": pending, "ending": ending},
    }
    return socket_bytes, capture, request


def run(sockets, capture, request, **overrides):
    inputs = {"frame": FRAME, "request": request, "authorized_request": request, "address": ADDRESS,
              "launch_id": LAUNCH, "challenge": CHALLENGE, "client_sha256": CLIENT,
              "policy_sha256": POLICY, "profile_sha256": PROFILE}
    inputs.update(overrides)
    return project(sockets, encode(capture), **inputs)


class ReturnSource(unittest.TestCase):
    def test_header_keeps_global_ordinal_and_original_samples(self):
        sockets, capture, request = fixture(FIRST)
        outcome = run(sockets, capture, request)
        observed = outcome["observation"]
        self.assertEqual(outcome["status"], "qualified_serial_return_shape")
        self.assertEqual(observed["ordinal"], FIRST)
        self.assertEqual(observed["entry_ns"], RAW["calls"][FIRST][4])
        self.assertEqual(observed["returned"], {"after_ns": RAW["calls"][FIRST][5], "bytes": "0000f01e"})
        self.assertEqual(observed["sample_ns"], capture["stop_before_ns"])
        self.assertEqual(outcome["geometry"]["ticket"],
                         {"socket": ADDRESS, "phase": 4, "offset": 0, "budget": 4})
        self.assertEqual(outcome["geometry"]["next_call"], (TCP.RELAY, "recv", 61470))

    def test_short_and_final_payload(self):
        sockets, capture, request = fixture(FIRST + 1)
        geometry = run(sockets, capture, request)["geometry"]
        self.assertEqual((geometry["cut"], geometry["before_have"], geometry["after_have"]), (4, 0, 52736))
        sockets, capture, request = fixture(NEXT_FRAME - 1)
        geometry = run(sockets, capture, request)["geometry"]
        self.assertEqual((geometry["before_have"], geometry["after_have"], geometry["returned_count"]),
                         (57344, 61470, 4126))
        self.assertEqual(geometry["forwarded"], 0)
        self.assertEqual(geometry["next_call"], (TCP.CLIENT, "send", len(FRAME)))

    def test_eof_is_committed_and_has_original_bracket(self):
        ordinal = FIRST + 2
        sockets, capture, request = fixture(ordinal, eof=True)
        outcome = run(sockets, capture, request)
        geometry = outcome["geometry"]
        self.assertEqual(geometry["result"], "eof")
        self.assertEqual((geometry["before_have"], geometry["after_have"]), (52736, 52736))
        self.assertTrue(geometry["closed"])
        self.assertEqual(outcome["observation"]["returned"]["bytes"], "")

    def test_authorization_and_independent_frame_are_exact(self):
        sockets, capture, request = fixture(FIRST + 1)
        self.assertIsNone(run(sockets, capture, request, authorized_request=None))
        self.assertIsNone(run(sockets, capture, request, authorized_request={**request, "ordinal": FIRST}))
        changed = FRAME[:4] + bytes([FRAME[4] ^ 1]) + FRAME[5:]
        self.assertIsNone(run(sockets, capture, request, frame=changed))
        earlier = {**request, "ordinal": FIRST, "demand": 4}
        self.assertIsNone(run(sockets, capture, earlier))
        sockets, capture, request = fixture(NEXT_FRAME - 1)
        self.assertIsNone(run(sockets, capture, request, frame=changed))

    def test_competing_callback_and_wrong_leg_are_unavailable(self):
        sockets, capture, request = fixture(FIRST, terminal="failed")
        self.assertIsNone(run(sockets, capture, request))
        sockets, capture, request = fixture(FIRST, terminal="pending")
        with self.assertRaisesRegex(ValueError, "authorized outstanding callback"):
            run(sockets, capture, request)
        sockets, capture, request = fixture(NEXT_FRAME)
        self.assertIsNone(run(sockets, capture, request))

    def test_modified_enrollment_or_late_sample_is_rejected(self):
        sockets, capture, request = fixture(FIRST)
        with self.assertRaisesRegex(ValueError, "qualified profile"):
            run(sockets, capture, request, address=ADDRESS + 1)
        late = copy.deepcopy(capture)
        late["stop_before_ns"] -= 1
        with self.assertRaisesRegex(ValueError, "outside the reached prefix"):
            run(sockets, late, request)


if __name__ == "__main__":
    unittest.main()
