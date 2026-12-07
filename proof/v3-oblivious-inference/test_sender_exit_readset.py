"""Controls for the singleton pidfd wait and its dispatcher integration."""
import ctypes
import errno
import fcntl
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

from addressed_reference import DispatchReceiptReference
from checkpoint_observer import CheckpointObserver, DispatcherObserver, PUBLICATION_DELAY_NS, ReceiptPublication
import sender_exit_readset as readset


class SenderExitReadSetTests(unittest.TestCase):
    def test_high_fd_before_exit_after_exit_and_after_reap(self):
        with subprocess.Popen([sys.executable, "-c", "input()"], stdin=subprocess.PIPE) as child:
            original = os.pidfd_open(child.pid)
            try:
                fd = fcntl.fcntl(original, fcntl.F_DUPFD_CLOEXEC, 1050)
            finally:
                os.close(original)
            try:
                self.assertFalse(readset.wait_for_sender_exit_read_set(fd, 1_000_000))
                child.stdin.write(b"done\n")
                child.stdin.close()
                self.assertTrue(readset.wait_for_sender_exit_read_set(fd))
                status = os.waitid(os.P_PIDFD, fd, os.WEXITED | os.WNOWAIT)
                self.assertEqual((status.si_pid, status.si_status), (child.pid, 0))
                poller = select.poll()
                poller.register(fd, select.POLLIN)
                self.assertEqual(poller.poll(0), [(fd, select.POLLIN)])
                self.assertTrue(readset.wait_for_sender_exit_read_set(fd, 0))
                self.assertEqual(child.wait(), 0)
                self.assertEqual(poller.poll(0), [(fd, select.POLLIN | select.POLLHUP)])
                self.assertTrue(readset.wait_for_sender_exit_read_set(fd, 0))
            finally:
                os.close(fd)
                if child.poll() is None:
                    child.kill()

    def test_interrupts_consume_one_budget_and_rebuild_the_set(self):
        fd = 1363
        word, bit = divmod(fd, readset._WORD_BITS)
        requested = []

        def interrupted(nfds, reads, writes, exceptions, interval, sigset):
            self.assertEqual(nfds, fd + 1)
            self.assertEqual(list(reads), [0] * word + [1 << bit])
            self.assertEqual((writes, exceptions, sigset), (None, None, None))
            ts = interval._obj
            requested.append(ts.seconds * 10**9 + ts.nanoseconds)
            reads[word] = 0
            ctypes.set_errno(errno.EINTR)
            return -1

        with patch.object(readset, "_pselect", interrupted), patch.object(
                readset.time, "monotonic_ns", side_effect=[100, 110, 190, 201]):
            self.assertFalse(readset.wait_for_sender_exit_read_set(fd, 100))
        self.assertEqual(requested, [100, 90, 10])

    def test_kernel_error_withholds_success(self):
        def fail(*args):
            ctypes.set_errno(errno.ENOMEM)
            return -1

        with patch.object(readset, "_pselect", fail), self.assertRaises(OSError) as failure:
            readset.wait_for_sender_exit_read_set(1)
        self.assertEqual(failure.exception.errno, errno.ENOMEM)

    def test_missing_or_unreadable_sender_never_reaches_child_status(self):
        with tempfile.TemporaryDirectory() as d:
            observer = DispatcherObserver(Path(d)/"ready", 1, start_ns=0)
            try:
                observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
                observer.use_sender_exit_read_set(both_receipts=True)
                for receipt in (None, (7, False), (7, True)):
                    join = Mock()
                    with patch.object(observer, "_receive", return_value=receipt), patch.object(
                            observer, "_sender_exit_read_set", return_value=False) as wait:
                        self.assertFalse(observer.receive_and_wait_for_sender_exit(on_exit=join))
                        self.assertEqual(wait.call_count, int(receipt is not None))
                        join.assert_not_called()
            finally:
                observer.__exit__(None,None,None)

    def test_both_receivers_use_the_selected_wait_after_publication(self):
        # Exercise real credentialed datagrams without needing a pinned model.
        program = """
import socket, sys
sys.stdin.buffer.read(1)
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
    sender.sendto(bytes([int(sys.argv[2])]), sys.argv[1])
sys.exit(int(sys.argv[3]))
"""
        for cover in (False, True):
            for bit, code, both in ((1,0,False),(1,1,False),(0,0,False),(1,0,True),(0,0,True),(0,1,True)):
                with self.subTest(cover=cover, bit=bit, code=code, both=both), tempfile.TemporaryDirectory() as d:
                    path = Path(d) / "ready"
                    if cover:
                        observer = DispatchReceiptReference(path, 1, None, start_ns=0)
                        observer.authorized = bit
                        observer.ready_record = b"V3A1" + bytes(12)
                    else:
                        observer = DispatcherObserver(path, 1, start_ns=0)
                    observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
                    observer.use_sender_exit_read_set(both_receipts=both)
                    args = [sys.executable, "-c", program, str(path), str(bit), str(code)]
                    try:
                        with subprocess.Popen(args, stdin=subprocess.PIPE) as child:
                            # Retain a live process fd while constructing the enrolled identity.
                            identity_fd = os.pidfd_open(child.pid)
                            try:
                                observer.client_pid = child.pid
                                observer.enrolled_inode = os.fstat(identity_fd).st_ino
                                if cover:
                                    observer.child = child
                                else:
                                    observer.joined_child = child
                                with patch.object(observer, "_sender_exit_read_set",
                                                  wraps=observer._sender_exit_read_set) as wait, patch.object(
                                        observer, "join_sender", wraps=observer.join_sender) as join:
                                    observer.thread.start()
                                    child.communicate(b"x", timeout=5)
                                    observer.thread.join(5)
                                    self.assertFalse(observer.thread.is_alive())
                                    self.assertEqual(wait.call_count, int(both or bit))
                                    self.assertEqual(join.call_count, wait.call_count)
                                    event = CheckpointObserver.result(observer, bit)
                                self.assertEqual(event.get("sender_exit_receipts"), "both" if both else None)
                                self.assertEqual(event["sender_exit_wait"], readset.PROFILE)
                                self.assertLessEqual(event["observed_ns"] + PUBLICATION_DELAY_NS,
                                                     time.monotonic_ns())
                                if cover:
                                    delivered = bool(select.select([observer.rx], [], [], 0)[0])
                                    self.assertEqual(delivered, bool(bit) and code == 0)
                                    if delivered:
                                        self.assertEqual(observer.rx.recv(17), observer.ready_record)
                            finally:
                                os.close(identity_fd)
                    finally:
                        observer.__exit__(None, None, None)


if __name__ == "__main__":
    unittest.main()
