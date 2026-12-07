"""Exercise worker framing and the scheduled cover consumer through a real FIFO."""
from io import BytesIO
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from addressed_reference import DispatchReceiptReference, REFUSED_EXIT_RECORD, STANDBY_RETIRED
from standby_worker import forward_record


class StandbyFrameTest(unittest.TestCase):
    def forward(self, body, scheduled, valid=True):
        read_fd, write_fd = os.pipe()
        evidence = {}
        try:
            if valid:
                forward_record(BytesIO(body), write_fd, evidence, scheduled)
            else:
                with self.assertRaises(ValueError):
                    forward_record(BytesIO(body), write_fd, evidence, scheduled)
            os.close(write_fd)
            write_fd = None
            frame = os.read(read_fd, 17)
            self.assertEqual(len(frame), 16)
            self.assertEqual(os.read(read_fd, 1), b"")
            return frame, evidence
        finally:
            if write_fd is not None:
                os.close(write_fd)
            os.close(read_fd)

    def consume(self, frame, scheduled, valid=True):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            os.mkfifo(root / "record")
            if scheduled:
                (root / "cleanup-eof").touch()
            receiver = DispatchReceiptReference(root / "notification", 5, None, start_ns=time.monotonic_ns(),
                                               direct_joined_handoff=True)
            receiver.standby = root
            receiver.stop_record = os.pipe()
            try:
                with os.fdopen(os.open(root / "record", os.O_RDWR | os.O_NONBLOCK), "wb", buffering=0) as port:
                    port.write(frame)
                    if valid:
                        receiver.prepare()
                    else:
                        with self.assertRaises(ValueError):
                            receiver.prepare()
                return receiver.record, set(receiver.events), receiver.prepared_before_deadline
            finally:
                receiver.__exit__(None, None, None)

    def test_record_and_retirement(self):
        for scheduled, body in ((False, REFUSED_EXIT_RECORD), (True, REFUSED_EXIT_RECORD), (True, b"")):
            with self.subTest(scheduled=scheduled, body=body):
                frame, evidence = self.forward(body, scheduled)
                self.assertEqual(frame, body or STANDBY_RETIRED)
                self.assertEqual(set(evidence), {"record_seen_ns" if body else "record_absent_at_exit_ns"})
                self.assertEqual(self.consume(frame, scheduled),
                                 (body or None, {"prepared_ns" if body else "retired_without_record_ns"}, bool(body)))

    def test_scheduled_forwarder_path_to_fifo_write(self):
        paths = []
        for body in (REFUSED_EXIT_RECORD, b""):
            offsets = []
            written = []
            def trace(frame, event, arg):
                if frame.f_code is forward_record.__code__:
                    frame.f_trace_opcodes = True
                    if event == "opcode" and not written:
                        offsets.append(frame.f_lasti)
                    return trace
            def write(fd, frame):
                written.append(bytes(frame))
                return len(frame)
            previous = sys.gettrace()
            try:
                with patch("standby_worker.os.write", side_effect=write):
                    sys.settrace(trace)
                    forward_record(BytesIO(body), 7, {}, True)
            finally:
                sys.settrace(previous)
            self.assertEqual(written, [body or STANDBY_RETIRED])
            paths.append(offsets)
        self.assertTrue(paths[0])
        self.assertEqual(*paths)

    def test_invalid_frames_cannot_install_or_retire(self):
        for body in (b"", STANDBY_RETIRED, REFUSED_EXIT_RECORD[:-1], b"!" * 16):
            frame, evidence = self.forward(body, bool(body), valid=False)
            self.assertEqual(evidence, {})
            self.assertEqual(self.consume(frame, True, valid=False), (None, set(), False))
        for frame, scheduled in ((STANDBY_RETIRED, False), (b"\0", True), (REFUSED_EXIT_RECORD + b"x", True)):
            self.assertEqual(self.consume(frame, scheduled, valid=False), (None, set(), False))
