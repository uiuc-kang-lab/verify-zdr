"""Replay the local producer's completed, failed and racing stopped cuts."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import platform
import runpy
from socket import socketpair
import sys
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import Mock

PRODUCER_PATH = Path(__file__).resolve().parent.parent / "padded-native-v2-serial-capture"
sys.path.insert(0, str(PRODUCER_PATH))
try:
    PRODUCER = runpy.run_path(str(PRODUCER_PATH / "test_capture.py"))
finally:
    sys.path.remove(str(PRODUCER_PATH))
CAPTURE = PRODUCER["capture"]
verify = runpy.run_path(str(Path(__file__).with_name("verify.py")))["verify"]


class ProducerProjection(PRODUCER["CaptureTest"], PRODUCER["PrivateCaptureTest"], PRODUCER["GuardedCaptureTest"]):
    def fixture(self, relay, should_complete, timeout, stop_outstanding=False, **controls):
        output, journal = super().fixture(relay, should_complete, timeout, stop_outstanding, **controls)
        sockets = (output / "socket-returns.json").read_bytes()
        protected = output.with_name("protected.json").read_bytes()
        allowed = None
        if stop_outstanding:
            allowed = {"ordinal": len(json.loads(sockets)["calls"]), "leg": "upstream_relay",
                       "method": "recv", "demand": 4}
        bindings = dict(
            address=PRODUCER["ADDRESS"], launch_id=PRODUCER["PROFILE"],
            challenge=PRODUCER["FIXTURE"]["frames"]()[0][4:].hex(),
            client_sha256=CAPTURE.sha(Path(sys.executable).read_bytes()),
            policy_sha256=CAPTURE.sha(PRODUCER["POLICY"]), profile_sha256=CAPTURE.profile(),
            platform="linux-" + platform.machine(),
        )
        projection = verify(sockets, protected, authorized_pending=allowed, **bindings)
        self.assertEqual(projection["status"], "qualified_capture_shape")
        expected_stop = (
            should_complete or stop_outstanding or controls.get("private_prompt") is not None
            or controls.get("reject_guard") or controls.get("stop_after_response") is not None
            or controls.get("stop_on_complete_response")
        )
        self.assertEqual(projection["ending"], "stopped" if expected_stop else "timeout")
        self.assertEqual(projection["admitted_callback"], allowed)
        if expected_stop:
            self.assertIsNone(projection["terminal_callback"])
        else:
            self.assertEqual(projection["terminal_callback"], {
                "ordinal": projection["returned_calls"], "leg": "upstream_relay",
                "method": "recv", "demand": 4, "ending": "timeout",
            })
        if controls.get("stop_error") == "original response frontier":
            # The stopped offer is a valid prefix. It cannot supply the nominated response.
            source = runpy.run_path(str(CAPTURE.PROOF / "padded-native-v2-serial-return-source/project.py"))
            nomination = controls["stop_after_response"]
            self.assertIsNone(source["project"](
                sockets, protected, frame=PRODUCER["FIXTURE"]["frames"]()[5],
                request=nomination, authorized_request=nomination, **bindings,
            ))
        return output, journal

    def test_committed_return_logged_after_stop_is_rejected(self):
        committed, resume = Event(), Event()
        address, epoch = PRODUCER["ADDRESS"], PRODUCER["PROFILE"]
        policy = PRODUCER["POLICY"]
        binary_pin = CAPTURE.sha(Path(sys.executable).read_bytes())
        frame = PRODUCER["FIXTURE"]["frames"]()[0]

        class PausedAfterCommit(CAPTURE.MediatedSocket):
            def recv(self, demand):
                part = super().recv(demand)
                if demand == len(frame) - 4:
                    committed.set()
                    if not resume.wait(5):
                        raise AssertionError("test did not release the committed return")
                return part

        with TemporaryDirectory() as work, ThreadPoolExecutor(max_workers=1) as worker:
            output = Path(work) / "session"
            output.mkdir()
            protected = Path(work) / "protected.json"
            client, client_peer = socketpair()
            relay, relay_peer = socketpair()
            with client, client_peer, relay, relay_peer:
                trace = CAPTURE.RECORDER["Log"]()
                journal = CAPTURE.RECORDER["Recorder"](Mock(spec=["stop"]), trace, address)
                gate = CAPTURE.SerialSockets(epoch, address, client, relay)
                cut = CAPTURE.CaptureCut(trace, gate, journal)
                stream = PausedAfterCommit(client, gate, CAPTURE.Leg.CLIENT)
                observed = CAPTURE.BASE["ObservedSocket"](stream, CAPTURE.BASE["LOCAL"], trace, None)

                client_peer.sendall(frame[:4])
                self.assertEqual(observed.recv(4), frame[:4])
                client_peer.sendall(frame[4:])
                result = worker.submit(observed.recv, len(frame) - 4)
                try:
                    self.assertTrue(committed.wait(5))
                    self.assertEqual(len(trace.rows), 1)
                    _, _, stopped = cut.stop()
                    self.assertIsNone(stopped.outstanding)
                    self.assertEqual(stopped.returned[-1].transferred, frame[4:])
                    self.assertIsNone(stopped.returned[-1].ending)
                finally:
                    resume.set()
                self.assertEqual(result.result(timeout=5), frame[4:])
                self.assertEqual(len(trace.rows), 2)

                CAPTURE.write_stop(cut, journal, trace, address, epoch, binary_pin, policy,
                                   output, protected, {}, [], False)

            sockets = (output / "socket-returns.json").read_bytes()
            record = json.loads(protected.read_bytes())
            calls = json.loads(sockets)["calls"]
            self.assertEqual(record["serial"]["ending"], "stopped")
            serial_rows = record["serial"]["returned"]
            self.assertEqual(len(calls), len(serial_rows))
            self.assertEqual(trace.parts, [row["transferred_hex"] for row in serial_rows])
            last = serial_rows[-1]
            self.assertEqual(calls[-1][:4], [last["leg"], last["method"], last["demand"], len(frame) - 4])
            self.assertGreater(calls[-1][5], record["stop_after_ns"])
            with self.assertRaisesRegex(ValueError, "socket row lies outside the reached prefix"):
                verify(sockets, protected.read_bytes(), address=address, launch_id=epoch,
                       challenge=frame[4:].hex(), client_sha256=binary_pin,
                       policy_sha256=CAPTURE.sha(policy), profile_sha256=CAPTURE.profile(),
                       platform="linux-" + platform.machine())


if __name__ == "__main__":
    unittest.main()
