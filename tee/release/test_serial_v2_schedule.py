"""Check the trusted serial schedule and its reached stop cuts."""
from concurrent.futures import ThreadPoolExecutor
import socket
from threading import Event
import unittest

from serial_v2_schedule import (
    Completion, Cut, Ending, Enrollment, Invocation, OperationPending, ScheduleError,
    ScheduleStopped, SerialSchedule,
)


class SerialScheduleTest(unittest.TestCase):
    def setUp(self):
        self.gate = SerialSchedule("selected epoch")
        self.enrollment = self.gate.enroll(8)

    def forbidden(self):
        self.fail("the denied callback ran")

    def test_only_original_enrollment_can_enter(self):
        impostor = Enrollment(self.enrollment.epoch, self.enrollment.address)
        with self.assertRaises(ScheduleError):
            self.gate.invoke(impostor, "receive", self.forbidden)
        with self.assertRaises(ScheduleError):
            self.gate.stop(impostor)
        with self.assertRaises(ScheduleError):
            self.gate.enroll(8)
        self.assertEqual(self.gate.invoke(self.enrollment, "receive", lambda: b"prefix"), b"prefix")
        self.assertEqual(self.gate.invoke(self.enrollment, "send", lambda: 2), 2)
        cut = self.gate.stop(self.enrollment)
        self.assertEqual(cut, Cut((Completion(Invocation(0, "receive"), b"prefix"),
                                   Completion(Invocation(1, "send"), 2)),
                                  None, Ending.STOPPED))
        self.assertEqual(self.gate.stop(self.enrollment), cut)
        with self.assertRaises(ScheduleStopped):
            self.gate.invoke(self.enrollment, "more", self.forbidden)
        with self.assertRaises(ScheduleError):
            self.gate.enroll(9)

    def test_stop_before_initial_callback(self):
        with self.assertRaises(ScheduleStopped):
            self.gate.stop(self.enrollment)
            self.gate.invoke(self.enrollment, "connect", self.forbidden)
        self.assertEqual(self.gate.snapshot(self.enrollment), Cut((), None, Ending.STOPPED))

    def test_reject_concurrent_work_and_freeze_outstanding_socket_read(self):
        entered = Event()
        local, peer = socket.socketpair()
        with local, peer:
            local.settimeout(3)

            def receive():
                entered.set()
                return local.recv(8)

            self.gate.invoke(self.enrollment, "earlier return", lambda: b"committed")
            with ThreadPoolExecutor(max_workers=1) as worker:
                first = worker.submit(self.gate.invoke, self.enrollment, "receive", receive)
                try:
                    self.assertTrue(entered.wait(2))
                    previous = Cut((Completion(Invocation(0, "earlier return"), b"committed"),),
                                   Invocation(1, "receive"), None)
                    self.assertEqual(self.gate.snapshot(self.enrollment), previous)
                    with self.assertRaises(OperationPending):
                        self.gate.invoke(self.enrollment, "send", self.forbidden)
                    stopped = self.gate.stop(self.enrollment)
                    self.assertEqual(stopped, Cut(previous.completed, previous.outstanding, Ending.STOPPED))
                finally:
                    peer.sendall(b"late")
                with self.assertRaises(ScheduleStopped):
                    first.result(timeout=2)
            self.assertEqual(self.gate.snapshot(self.enrollment), stopped)

    def test_each_returned_error_retires_after_the_exact_prefix(self):
        for error, ending in (
            (InterruptedError("interrupted fixture"), Ending.INTERRUPTED),
            (OSError("failed fixture"), Ending.FAILED),
            (TimeoutError("timed out fixture"), Ending.TIMEOUT),
        ):
            with self.subTest(ending=ending):
                gate = SerialSchedule("error epoch")
                enrollment = gate.enroll(4)
                gate.invoke(enrollment, "short write", lambda: 1)
                attempts = []

                def fail():
                    attempts.append(error)
                    raise error

                with self.assertRaises(type(error)) as raised:
                    gate.invoke(enrollment, "send", fail)
                self.assertIs(raised.exception, error)
                expected = Cut((Completion(Invocation(0, "short write"), 1),
                                Completion(Invocation(1, "send"), None, ending)), None, ending)
                self.assertEqual(gate.snapshot(enrollment), expected)
                self.assertEqual(gate.stop(enrollment), expected)
                self.assertEqual(attempts, [error])
                with self.assertRaises(ScheduleStopped):
                    gate.invoke(enrollment, "retry", self.forbidden)

    def test_socket_timeout_commits_one_terminal_return(self):
        first, peer = socket.socketpair()
        with first, peer:
            first.settimeout(0.01)
            with self.assertRaises(TimeoutError):
                self.gate.invoke(self.enrollment, "receive", lambda: first.recv(1))
        self.assertEqual(self.gate.snapshot(self.enrollment),
                         Cut((Completion(Invocation(0, "receive"), None, Ending.TIMEOUT),), None, Ending.TIMEOUT))

    def test_late_error_after_stop_stays_outside_the_frozen_cut(self):
        def late_failure():
            self.gate.stop(self.enrollment)
            raise InterruptedError("late result")

        with self.assertRaises(ScheduleStopped) as raised:
            self.gate.invoke(self.enrollment, "receive", late_failure)
        self.assertIsNone(raised.exception.__context__)
        self.assertEqual(self.gate.snapshot(self.enrollment), Cut((), Invocation(0, "receive"), Ending.STOPPED))

    def test_invalid_callback_result_retires(self):
        with self.assertRaises(TypeError):
            self.gate.invoke(self.enrollment, "receive", lambda: bytearray(b"mutable"))
        self.assertEqual(self.gate.snapshot(self.enrollment),
                         Cut((Completion(Invocation(0, "receive"), None, Ending.FAILED),), None, Ending.FAILED))


if __name__ == "__main__":
    unittest.main()
