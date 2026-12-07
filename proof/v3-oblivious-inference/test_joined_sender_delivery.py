"""Stop the addressed writer after the kernel has queued the record."""
from pathlib import Path
import socket
import tempfile
import threading
import unittest
from unittest.mock import Mock, patch

from addressed_reference import DispatchReceiptReference


class JoinedSenderDeliveryTest(unittest.TestCase):
    def test_queued_before_recorded_send(self):
        for abandon in (False, True):
            with self.subTest(abandon=abandon), tempfile.TemporaryDirectory() as directory:
                observer = DispatchReceiptReference(Path(directory) / "ready", 1, None, start_ns=0)
                observer.ready_record = b"V3A1" + bytes(12)
                observer.public_received.publish(b"\x01", 1)
                observer.child = Mock()
                observer.child.wait.return_value = 0
                accepted = threading.Event()
                resume = threading.Event()
                failures = []
                tx = observer.tx

                def pending_send(data):
                    count = tx.send(data)
                    accepted.set()
                    if not resume.wait(5):
                        raise TimeoutError("test writer did not resume")
                    if abandon:
                        raise InterruptedError("injected failure after kernel acceptance")
                    return count

                def receive():
                    try:
                        observer.receive()
                    except Exception as exc:
                        failures.append(exc)

                writer = threading.Thread(target=receive)
                try:
                    with patch.object(observer, 'receive_and_wait_for_sender_exit', return_value=True), \
                         patch.object(observer, 'tx', Mock(send=pending_send)), \
                         patch("addressed_reference.decode_record", return_value=b"") as decode:
                        observer.consumer.start()
                        writer.start()
                        try:
                            self.assertTrue(accepted.wait(5))
                            self.assertFalse(observer.announced.is_set())
                            self.assertNotIn("private_send_return_ns", observer.events)
                            self.assertEqual(observer.rx.recv(17, socket.MSG_PEEK), observer.ready_record)
                            decode.assert_not_called()
                        finally:
                            resume.set()
                            writer.join(5)
                            observer.consumer.join(5)
                        self.assertFalse(writer.is_alive() or observer.consumer.is_alive())
                        self.assertTrue(observer.announced.is_set())
                        self.assertEqual([type(exc) for exc in failures],
                                         [InterruptedError] if abandon else [])
                        self.assertEqual("private_read_return_ns" in observer.events, not abandon)
                        observer.rx.setblocking(False)
                        if abandon:
                            decode.assert_not_called()
                            self.assertEqual(observer.rx.recv(17, socket.MSG_DONTWAIT), observer.ready_record)
                        else:
                            decode.assert_called_once()
                            self.assertTrue(observer.private_text_present)
                            self.assertEqual(observer.private_answer, b"")
                            with self.assertRaises(BlockingIOError):
                                observer.rx.recv(17, socket.MSG_DONTWAIT)
                finally:
                    observer.__exit__(None, None, None)


if __name__ == "__main__":
    unittest.main()
