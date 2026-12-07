"""Local real-socket fixtures and negative checks for stopped serial projection."""
import copy
import hashlib
import json
import platform
from pathlib import Path
import runpy
from socket import socketpair
from threading import Event, Thread
import time
import unittest

PROJECTION = runpy.run_path(str(Path(__file__).with_name("verify.py")))
CLOCK = PROJECTION["CLOCK"]
ORIGINAL = PROJECTION["ORIGINAL"]
SCHEMA = PROJECTION["SCHEMA"]
verify = PROJECTION["verify"]

from serial_v2_schedule import ScheduleStopped
from serial_v2_sockets import Leg, SerialSockets


ADDRESS = 19
LAUNCH = "qualified-fixture-epoch"
CHALLENGE = bytes(range(32))
CLIENT_SHA = "12" * 32
POLICY_SHA = "34" * 32
PROFILE = {"local/capture.py": "56" * 32}
PLATFORM = "linux-" + platform.machine()


def encode(data):
    return (json.dumps(data, sort_keys=True) + "\n").encode()


def request(call):
    return {"ordinal": call.ordinal, "leg": call.leg.value, "method": call.method.value,
            "demand": call.demand}


def gate_snapshot(prefix):
    return {
        "epoch": prefix.epoch, "address": prefix.address,
        "returned": [{**request(row.request),
                      "transferred_hex": None if row.transferred is None else row.transferred.hex(),
                      "ending": None if row.ending is None else row.ending.value}
                     for row in prefix.returned],
        "outstanding": None if prefix.outstanding is None else request(prefix.outstanding),
        "ending": None if prefix.ending is None else prefix.ending.value,
    }


def fixture(*, pending=False):
    tcp = ORIGINAL["tcp"]
    log = tcp.Log()
    release_thread = Event()
    late = []
    client_gate, client_peer = socketpair()
    relay_gate, relay_peer = socketpair()
    worker = None
    try:
        sockets = SerialSockets(LAUNCH, ADDRESS, client_gate, relay_gate)
        # Commit an original challenge header via a real socket callback.
        client_peer.sendall(b"\0\0\0\x20")
        before = log.elapsed_ns()
        part = sockets.recv(Leg.CLIENT, 4)
        log.returned(tcp.CLIENT, "recv", 4, part, before, log.elapsed_ns())
        if pending:
            def blocked():
                release_thread.set()
                try:
                    sockets.recv(Leg.CLIENT, 32)
                except ScheduleStopped:
                    late.append("discarded")
            worker = Thread(target=blocked)
            worker.start()
            if not release_thread.wait(2):
                raise AssertionError("socket callback thread did not start")
            deadline = time.monotonic() + 2
            while sockets.snapshot().outstanding is None:
                if time.monotonic() > deadline:
                    raise AssertionError("callback never reached the gate")
                time.sleep(.001)
        else:
            client_peer.sendall(CHALLENGE)
            before = log.elapsed_ns()
            part = sockets.recv(Leg.CLIENT, 32)
            log.returned(tcp.CLIENT, "recv", 32, part, before, log.elapsed_ns())
        lower = log.elapsed_ns()
        prefix = sockets.stop()
        upper = log.elapsed_ns()
    finally:
        for stream in (client_gate, client_peer, relay_gate, relay_peer):
            stream.close()
        if worker is not None:
            worker.join(3)
            if worker.is_alive() or late != ["discarded"]:
                raise AssertionError("post-stop callback escaped the frozen prefix")
    socket_data = encode(log.archive())
    capture = {
        "schema": SCHEMA, "platform": PLATFORM, "clock": CLOCK,
        "address": ADDRESS, "launch_id": LAUNCH, "challenge": None if pending else CHALLENGE.hex(),
        "client_sha256": CLIENT_SHA, "policy_sha256": POLICY_SHA,
        "socket_returns_sha256": hashlib.sha256(socket_data).hexdigest(),
        "profile_sha256": PROFILE, "stop_before_ns": lower, "stop_after_ns": upper,
        "serial": gate_snapshot(prefix), "observations": [], "ownership_checks": [],
        "completed_fixture": False,
    }
    return socket_data, capture


def confirm(socket_data, capture, **overrides):
    arguments = {"address": ADDRESS, "launch_id": LAUNCH, "challenge": capture["challenge"],
                 "client_sha256": CLIENT_SHA, "policy_sha256": POLICY_SHA, "profile_sha256": PROFILE, "platform": PLATFORM}
    arguments.update(overrides)
    return verify(socket_data, encode(capture), **arguments)


class StopProjection(unittest.TestCase):
    def test_real_socket_frame_prefix(self):
        sockets, record = fixture()
        witness = confirm(sockets, record)
        self.assertEqual(witness["status"], "qualified_capture_shape")
        self.assertEqual(witness["returned_calls"], 2)
        self.assertEqual(witness["challenge_bytes_observed"], 32)
        self.assertEqual(witness["frame_prefix"]["received_body_bytes"], 32)
        self.assertEqual(witness["completed_frames"], [])
        self.assertEqual(witness["admitted_callback"], None)

    def test_exact_pending_authorization_and_late_return(self):
        sockets, record = fixture(pending=True)
        pending = record["serial"]["outstanding"]
        with self.assertRaisesRegex(ValueError, "authorized outstanding"):
            confirm(sockets, record)
        with self.assertRaisesRegex(ValueError, "authorized outstanding"):
            confirm(sockets, record, authorized_pending={**pending, "demand": 31})
        witness = confirm(sockets, record, authorized_pending=pending)
        self.assertEqual(witness["admitted_callback"], pending)
        self.assertEqual(witness["returned_calls"], 1)
        self.assertNotIn("entered_ns", witness["admitted_callback"])

        injected = copy.deepcopy(record)
        injected["serial"]["outstanding"] = None
        injected["serial"]["returned"].append({**pending, "transferred_hex": "", "ending": None})
        with self.assertRaisesRegex(ValueError, "original socket prefix"):
            confirm(sockets, injected)

    def test_extra_native_socket_return_is_rejected(self):
        sockets, record = fixture()
        log = json.loads(sockets)
        log["calls"].append(log["calls"][-1])
        changed = encode(log)
        record["socket_returns_sha256"] = hashlib.sha256(changed).hexdigest()
        with self.assertRaisesRegex(ValueError, "original socket prefix"):
            confirm(changed, record)

    def test_mismatched_binding_or_frame_or_clock(self):
        sockets, record = fixture()
        for overrides in (
            {"address": ADDRESS + 1}, {"launch_id": "crossed"}, {"client_sha256": "98" * 32},
            {"policy_sha256": "76" * 32}, {"profile_sha256": {"local/capture.py": "21" * 32}},
            {"challenge": "ff" * 32},
        ):
            with self.subTest(overrides=overrides), self.assertRaisesRegex(ValueError, "qualified profile"):
                confirm(sockets, record, **overrides)
        bad = copy.deepcopy(record)
        bad["serial"]["returned"][1]["leg"] = "upstream_relay"
        with self.assertRaisesRegex(ValueError, "different original socket"):
            confirm(sockets, bad)
        bad = copy.deepcopy(record)
        bad["stop_before_ns"] = 0
        with self.assertRaisesRegex(ValueError, "outside the reached prefix"):
            confirm(sockets, bad)

    def test_terminal_failure_has_no_fabricated_socket_row(self):
        sockets, record = fixture(pending=True)
        gate = record["serial"]
        pending = gate["outstanding"]
        gate["outstanding"] = None
        gate["ending"] = "timeout"
        gate["returned"].append({**pending, "transferred_hex": None, "ending": "timeout"})
        witness = confirm(sockets, record)
        self.assertEqual(witness["returned_calls"], 1)
        self.assertEqual(witness["terminal_callback"]["ending"], "timeout")
        self.assertEqual(witness["frame_prefix"]["received_body_bytes"], 0)
        gate["returned"].append({**pending, "ordinal": 2, "transferred_hex": "12", "ending": None})
        with self.assertRaisesRegex(ValueError, "sole terminal callback"):
            confirm(sockets, record)

    def test_premature_custody_and_unreached_notice_rejected(self):
        sockets, record = fixture()
        bad = copy.deepcopy(record)
        bad["ownership_checks"] = ["offer"]
        with self.assertRaisesRegex(ValueError, "frame frontier"):
            confirm(sockets, bad)
        bad = copy.deepcopy(record)
        bad["observations"] = [{"event": "prompt", "address": ADDRESS, "received_ns": 0, "accepted": True}]
        with self.assertRaisesRegex(ValueError, "no causal original cut"):
            confirm(sockets, bad)


if __name__ == "__main__":
    unittest.main()
