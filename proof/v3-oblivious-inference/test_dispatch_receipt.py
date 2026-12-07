import os
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest.mock import patch

from checkpoint_observer import DISPATCH_DELAY_NS, DispatcherObserver


class DispatchReceiptTest(unittest.TestCase):
    def test_online_release_boundary(self):
        target = 10**9 + DISPATCH_DELAY_NS
        for data, sample, valid in (
            (b"\0", target - 1, False),
            (b"\1", target - 1, False),
            (b"", target, False),
            (b"\2", target, False),
            (b"\1extra", target, False),
            (b"\0", target, True),
            (b"\1", target + 1, True),
        ):
            with self.subTest(data=data, sample=sample), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "notification"
                with patch("checkpoint_observer.time.monotonic_ns", return_value=sample):
                    with DispatcherObserver(path, 1, start_ns=0) as observer:
                        observer.enroll_client(os.getpid())
                        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                            sender.sendto(data, str(path))
                            if not valid:
                                sender.sendto(b"\0", str(path))
                        observer.thread.join(2)
                        self.assertFalse(observer.thread.is_alive())
                        self.assertEqual(observer.public_received.is_set(), valid)
                        if valid:
                            self.assertEqual(observer.result(data[0])["observed_ns"], sample)
                        else:
                            self.assertIsNone(observer.message)
                            with self.assertRaisesRegex(ValueError, "incorrect readiness disclosure"):
                                observer.result(None)


    def test_sender_identity_at_first_receive(self):
        # The parent and child have the same UID and can write the same byte.
        program = ("import socket,sys; sys.stdin.buffer.read(1); "
                   "s=socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM); "
                   "s.sendto(bytes([1]), sys.argv[1])")
        for first in ("enrolled", "foreign", "unenrolled"):
            with self.subTest(first=first), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "notification"
                with DispatcherObserver(path, 1, start_ns=0) as observer:
                    with subprocess.Popen([sys.executable, "-c", program, path], stdin=subprocess.PIPE) as child:
                        if first != "unenrolled":
                            observer.enroll_client(child.pid)
                        if first == "foreign":
                            with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as other:
                                other.sendto(b"\1", str(path))
                        child.communicate(b"x", timeout=3)
                        self.assertEqual(child.returncode, 0)
                        if first == "enrolled":
                            self.assertEqual(observer.result(1)["sender_pid"], child.pid)
                        else:
                            with self.assertRaisesRegex(ValueError, "incorrect readiness disclosure"):
                                observer.result(None)
                            self.assertFalse(observer.public_received.is_set())
                            self.assertIsNone(observer.message)

    def test_same_process_wrong_bit_wakes_before_result_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "notification"
            with DispatcherObserver(path, 1, start_ns=0) as observer:
                observer.enroll_client(os.getpid())
                with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                    sender.sendto(bytes([0]), str(path))
                self.assertTrue(observer.public_received.wait(2))
                with self.assertRaisesRegex(ValueError, "incorrect readiness disclosure"):
                    observer.result(1)

    def test_cover_receiver_qualifies_wake_against_local_latch(self):
        from addressed_reference import DispatchReceiptReference
        from checkpoint_observer import CheckpointObserver
        for latch, byte in ((None, 0), (None, 1), (0, 1), (1, 0), (0, 0), (1, 1)):
            with self.subTest(latch=latch, byte=byte), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "notification"
                observer = DispatchReceiptReference(path, 1, None, start_ns=0)
                try:
                    CheckpointObserver.enroll_client(observer, os.getpid())
                    observer.authorized = latch
                    with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                        sender.sendto(bytes([byte]), str(path))
                    CheckpointObserver.receive(observer)
                    self.assertEqual(observer.public_received.is_set(), byte == latch)
                    self.assertEqual(observer.message is not None, byte == latch)
                    self.assertEqual(observer.invalid_packet, byte != latch)
                finally:
                    observer.__exit__(None, None, None)

    def test_stop_before_receipt_publication(self):
        from addressed_reference import DispatchReceiptReference
        from checkpoint_observer import CheckpointObserver
        for cover in (False, True):
            with self.subTest(cover=cover), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "notification"
                if cover:
                    observer = DispatchReceiptReference(path, 1, None, start_ns=0)
                    observer.authorized = 0
                else:
                    observer = DispatcherObserver(path, 1, start_ns=0)
                before_set, resume = threading.Event(), threading.Event()
                publish = observer.public_received.publish

                def gated_publish(data, observed):
                    before_set.set()
                    resume.wait()
                    publish(data, observed)

                try:
                    CheckpointObserver.enroll_client(observer, os.getpid())
                    with patch.object(observer.public_received, "publish", gated_publish):
                        observer.thread.start()
                        try:
                            with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                                sender.sendto(bytes([0]), str(path))
                            self.assertTrue(before_set.wait(2))
                            self.assertIsNone(observer.message)
                            self.assertFalse(observer.public_received.is_set())
                        finally:
                            resume.set()
                            observer.thread.join(3)
                    self.assertFalse(observer.thread.is_alive())
                    self.assertEqual(observer.message[0], bytes([0]))
                    self.assertTrue(observer.public_received.is_set())
                finally:
                    observer.__exit__(None, None, None)

    def test_receipt_publication_wait_and_duplicate(self):
        from checkpoint_observer import ReceiptPublication
        receipt = ReceiptPublication()
        self.assertFalse(receipt.wait(0))
        arrived = threading.Event()
        result = []

        def await_receipt():
            arrived.set()
            result.append(receipt.wait(3))

        waiter = threading.Thread(target=await_receipt)
        waiter.start()
        try:
            self.assertTrue(arrived.wait(2))
            receipt.publish(bytes([0]), 7)
            waiter.join(2)
            self.assertEqual(result, [True])
        finally:
            waiter.join(4)
        with self.assertRaisesRegex(ValueError, "duplicate receipt publication"):
            receipt.publish(bytes([1]), 8)
        self.assertTrue(receipt.wait(0))
        self.assertEqual(receipt.message, (bytes([0]), 7))

    def test_pid_match_with_different_process_key(self):
        # Use two real pidfs keys and synthesize reuse of the numeric PID.
        with tempfile.TemporaryDirectory() as tmp, subprocess.Popen(
                [sys.executable, "-c", "import sys;sys.stdin.read()"], stdin=subprocess.PIPE) as child:
            try:
                path = Path(tmp) / "notification"
                with DispatcherObserver(path, 1, start_ns=0) as observer:
                    observer.enroll_client(child.pid)
                    observer.client_pid = os.getpid()
                    with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                        sender.sendto(b"\1", str(path))
                    with self.assertRaisesRegex(ValueError, "incorrect readiness disclosure"):
                        observer.result(None)
                    self.assertFalse(observer.public_received.is_set())
            finally:
                child.communicate(timeout=3)

    def test_dequeue_after_child_reaped(self):
        from notification_receiver import PASS_PIDFD, enrolled_inode, receive_packet
        tx, rx = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        with tx, rx:
            rx.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
            rx.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
            send = ("import os,sys; sys.stdin.buffer.read(1); "
                    "os.write(int(sys.argv[1]),bytes([0]))")
            with subprocess.Popen([sys.executable, "-c", send, str(tx.fileno())],
                                  stdin=subprocess.PIPE, pass_fds=(tx.fileno(),)) as child:
                key = enrolled_inode(child.pid)
                child.communicate(b"x", timeout=3)
                self.assertEqual(child.returncode, 0)
                data, _, pid, inode = receive_packet(rx)
                self.assertEqual((data, pid, inode), (b"\0", child.pid, key))

    def test_received_descriptors_closed_on_rejection(self):
        from notification_receiver import FD, PASS_PIDFD, receive_packet
        tx, rx = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        with tx, rx, open(os.devnull, "rb") as extra:
            rx.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
            rx.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
            before = set(os.listdir("/proc/self/fd"))
            for _ in range(3):
                tx.sendmsg([b"\1"], [(socket.SOL_SOCKET, socket.SCM_RIGHTS, FD.pack(extra.fileno()))])
                with self.assertRaises(ValueError):
                    receive_packet(rx)
            self.assertEqual(set(os.listdir("/proc/self/fd")), before)

    def test_publication_bracket_replay(self):
        from development_profiles import DISPATCH_REAL
        from replay_session import checkpoint_result
        t = 10**9 + DISPATCH_DELAY_NS
        event = dict(start_ns=0, deadline_ns=10**9, observed_ns=t, bit=1,
                     sender_pid=3, enrolled_inode=7, sender_inode=7, publication_ns=[t, t])
        report = dict(client_sha256=DISPATCH_REAL, checkpoint_seconds=1, checkpoint_client_pid=3)
        self.assertEqual(checkpoint_result(dict(report, readiness=event)), event)
        from checkpoint_observer import PUBLICATION_DELAY_NS
        gated = dict(event, publication_delay_ns=PUBLICATION_DELAY_NS)
        self.assertEqual(checkpoint_result(dict(report, readiness=gated)), gated)
        target = t + PUBLICATION_DELAY_NS
        signaled = dict(gated, publication_signal_ns=[target, target])
        self.assertEqual(checkpoint_result(dict(report, readiness=signaled)), signaled)
        for bad in (dict(signaled, publication_signal_ns=[target-1,target]),
                    dict(signaled, publication_ns=[t,target+1]),
                    dict(event, publication_signal_ns=[target,target]),
                    dict(signaled, publication_signal_ns=[target,True])):
            with self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness=bad))
        from checkpoint_observer import RECEIPT_POLL_NS
        polled = dict(gated, publication_poll_ns=RECEIPT_POLL_NS)
        self.assertEqual(checkpoint_result(dict(report, readiness=polled)), polled)
        for bad in (dict(polled, publication_signal_ns=[target,target]),
                    dict(event, publication_poll_ns=RECEIPT_POLL_NS),
                    dict(polled, publication_poll_ns=True)):
            with self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness=bad))
        for delay in (0, True, PUBLICATION_DELAY_NS+1):
            with self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness=dict(event, publication_delay_ns=delay)))
        for span in (None, [], [t], [t-1, t], [t+1, t], [True, t]):
            with self.subTest(span=span), self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness=dict(event, publication_ns=span)))
        for missing in (("enrolled_inode", "sender_inode"), ("sender_pid",)):
            with self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness={k:v for k,v in event.items() if k not in missing}))

    def test_gate_checks_clock_on_queries_and_waits(self):
        from checkpoint_observer import ReceiptPublication
        receipt = ReceiptPublication(delay_ns=20)
        with patch("checkpoint_observer.time.monotonic_ns", return_value=119) as now:
            self.assertFalse(receipt.wait(0))
            receipt._install(bytes([0]), 100)
            self.assertIsNone(receipt.message)
            self.assertFalse(receipt.is_set())
            self.assertFalse(receipt.wait(0))
            now.return_value = 120
            self.assertTrue(receipt.wait(0))
            self.assertEqual(receipt.message, (bytes([0]), 100))
            self.assertTrue(receipt.is_set())
        late = ReceiptPublication(delay_ns=20)
        with patch("checkpoint_observer.time.monotonic_ns", return_value=121), patch(
                "checkpoint_observer.wait_until") as timer:
            late.publish(bytes([1]), 100)
            timer.assert_called_once_with(120)
            self.assertEqual(late.message, (bytes([1]), 100))

    def test_gated_reader_resumes_on_its_own_timer(self):
        from checkpoint_observer import ReceiptPublication
        receipt = ReceiptPublication(delay_ns=20)
        parked, installed = threading.Event(), threading.Event()
        resume_reader, resume_publisher = threading.Event(), threading.Event()
        results = []
        reader = threading.Thread(target=lambda: results.append(receipt.wait(3)))
        publisher = threading.Thread(target=receipt.publish, args=(bytes([1]), 100))

        def sleep_until_timer(_):
            if threading.current_thread() is reader:
                parked.set()
                resume_reader.wait(4)
            else:
                installed.set()
                resume_publisher.wait(4)

        with patch.object(receipt._condition, "notify_all", wraps=receipt._condition.notify_all) as notify, patch(
                "checkpoint_observer.time.monotonic_ns", return_value=119) as clock, patch(
                "checkpoint_observer.wait_until", sleep_until_timer):
            reader.start()
            try:
                self.assertTrue(parked.wait(2))
                publisher.start()
                self.assertTrue(installed.wait(2))
                self.assertFalse(receipt.is_set())
                clock.return_value = 120
                resume_publisher.set()
                publisher.join(2)
                self.assertFalse(publisher.is_alive())
                self.assertTrue(receipt.is_set())
                self.assertEqual(results, [])
                notify.assert_not_called()
            finally:
                clock.return_value = 120
                resume_publisher.set()
                resume_reader.set()
                if publisher.ident is not None:
                    publisher.join(3)
                reader.join(3)
            self.assertEqual(results, [True])

    def test_wait_skips_elapsed_ticks_and_clips_to_deadline(self):
        from checkpoint_observer import ReceiptPublication, RECEIPT_POLL_NS
        receipt = ReceiptPublication(delay_ns=20)
        period = RECEIPT_POLL_NS
        end = 100 + 2 * period + period // 2
        ticks = [100, 100, 100 + 2 * period + 7, end]
        with patch("checkpoint_observer.time.monotonic_ns", side_effect=ticks), patch(
                "checkpoint_observer.wait_until") as sleep:
            self.assertFalse(receipt.wait((end-100)/10**9))
            self.assertEqual([c.args[0] for c in sleep.call_args_list],
                             [100 + period, end])

    def test_replay_absolute_publisher_timer(self):
        from publication_timer import check
        from replay_wake_order import RESTART
        reader = {"tid": 11, "thread_inode": 29}
        event = {"observed_ns": 100, "publication_delay_ns": 20}
        call = "clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, {tv_sec=0, tv_nsec=120}, NULL)"
        done = call + " = 0"
        retry = call + RESTART
        record = dict(reader, rows=[retry, done])
        self.assertEqual(check(record, reader, event), {"target_ns": 120, "interruptions": 1})
        extra = dict(record, rows=[done, done.replace("120", "121")])
        self.assertEqual(check(extra, reader, event, 121)["later_completed_targets_ns"], [121])
        for limit in (None, 120):
            with self.assertRaises(ValueError):
                check(extra, reader, event, limit)
        for rows in ([], [retry], [done, done], [done.replace("120", "121")],
                     [retry.replace("120", "119"), done], [done.replace("MONOTONIC", "REALTIME")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                check(dict(record, rows=rows), reader, event)
        with self.assertRaises(ValueError):
            check(dict(record, thread_inode=30), reader, event)

    def test_gate_releases_waiter_without_another_send(self):
        import time
        from checkpoint_observer import MeasuredReceiptPublication
        receipt = MeasuredReceiptPublication(delay_ns=5_000_000)
        parked = threading.Event()
        returned = []
        from public_ticks import wait_until

        def wait_for_message():
            result = receipt.wait(2)
            returned.append((result, time.monotonic_ns()))

        reader = threading.Thread(target=wait_for_message)
        def timed_sleep(target_ns):
            if threading.current_thread() is reader:
                parked.set()
            wait_until(target_ns)

        with patch("checkpoint_observer.wait_until", timed_sleep), patch.object(
                receipt._condition, "notify_all", wraps=receipt._condition.notify_all) as notify:
            reader.start()
            try:
                self.assertTrue(parked.wait(1))
                observed = time.monotonic_ns()
                receipt.publish(bytes([1]), observed)
            finally:
                reader.join(3)
            notify.assert_not_called()
        self.assertEqual(len(returned), 1)
        self.assertTrue(returned[0][0])
        self.assertGreaterEqual(returned[0][1], observed + receipt.delay_ns)
        self.assertEqual(receipt.message, (bytes([1]), observed))
        self.assertLessEqual(receipt.bracket_ns[0], receipt.bracket_ns[1])

    def test_replayed_sender_evidence(self):
        from development_profiles import DISPATCH_REAL
        from replay_session import checkpoint_result
        event = dict(start_ns=0, deadline_ns=10**9, observed_ns=10**9 + DISPATCH_DELAY_NS, bit=0)
        report = dict(client_sha256=DISPATCH_REAL, checkpoint_seconds=1,
                      checkpoint_client_pid=42, readiness=event)
        self.assertNotIn("sender_pid", checkpoint_result(report))
        event["sender_pid"] = 42
        self.assertEqual(checkpoint_result(report)["sender_pid"], 42)
        for pid in (43, None, True):
            with self.subTest(pid=pid), self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness=dict(event, sender_pid=pid)))
        for extra in ({"sender_inode": 7}, {"enrolled_inode": 7}, {"sender_inode": 8, "enrolled_inode": 7}):
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, "process identity"):
                checkpoint_result(dict(report, readiness=dict(event, **extra)))
        both = dict(event, sender_inode=7, enrolled_inode=7)
        self.assertEqual(checkpoint_result(dict(report, readiness=both)), both)
