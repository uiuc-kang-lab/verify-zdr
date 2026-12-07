import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import unittest

from canonical_candidate_replay import private_notification_binding
from checkpoint_observer import DispatcherObserver, private_notification


class PrivateNotificationTest(unittest.TestCase):
    def test_receipt_alphabet_and_owner_opcode_checks(self):
        from notification_receiver import CREDENTIALS, readiness_byte, readiness_credentials
        credentials = [(socket.SOL_SOCKET, socket.SCM_CREDENTIALS, CREDENTIALS.pack(42, 3, 4))]
        for data in [None, [0], bytearray([0]), memoryview(b"\1"), b"", b"\0\0", *(bytes([i]) for i in range(256))]:
            self.assertEqual(readiness_byte(data), data in (b"\0", b"\1"))
            for accepted in (None, (b"P",), (b"A", b"\0")):
                if data in ((b"\0", b"\1") if accepted is None else accepted):
                    self.assertEqual(readiness_credentials(data, credentials, 0, accepted), (42, 3, 4))
                else:
                    with self.assertRaisesRegex(ValueError, "invalid readiness datagram"):
                        readiness_credentials(data, credentials, 0, accepted)

    def test_enrollment_delivery_and_teardown(self):
        with tempfile.TemporaryDirectory() as work:
            capture = Path(work)
            nominal = capture/"readiness.sock"
            nominal.write_text("independent capture file")
            with private_notification(DispatcherObserver, nominal, 1, start_ns=0) as observer:
                live = Path(observer.env["V3_CHECKPOINT_SOCKET"])
                self.assertNotEqual(live.parent, capture)
                self.assertEqual(live.parent.stat().st_mode & 0o777, 0o700)
                observer.enroll_client(os.getpid())
                endpoint = json.loads((capture/"notification-endpoint.json").read_text())
                binding = json.loads((capture/"notification-namespace.json").read_text())
                private_notification_binding(binding, endpoint["receiver"])
                for change in (dict(directory_mode=0o750), dict(receiver=[0, 1]),
                               dict(directory=binding["node"]), dict(uid=True)):
                    with self.assertRaises(ValueError):
                        private_notification_binding(dict(binding, **change), endpoint["receiver"])
                with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                    sender.connect(str(live))
                    sender.send(b"\0")
                self.assertEqual(observer.result(0)["sender_pid"], os.getpid())
            self.assertFalse(live.parent.exists())
            self.assertEqual(nominal.read_text(), "independent capture file")

    @unittest.skipUnless(os.geteuid() == 0, "separate filesystem uid requires root")
    def test_directory_blocks_other_uid(self):
        with tempfile.TemporaryDirectory() as work:
            with private_notification(DispatcherObserver, Path(work)/"readiness.sock", 1, start_ns=0) as observer:
                live = observer.env["V3_CHECKPOINT_SOCKET"]
                command = """import socket, sys
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
    try:
        sender.connect(sys.argv[1])
    except PermissionError:
        sys.exit(0)
    sys.exit(1)
"""
                subprocess.run([sys.executable, "-c", command, live], user=65534,
                               group=65534, extra_groups=(), check=True, cwd="/")
                observer.enroll_client(os.getpid())
                with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                    sender.sendto(b"\0", live)
                self.assertEqual(observer.result(0)["bit"], 0)
