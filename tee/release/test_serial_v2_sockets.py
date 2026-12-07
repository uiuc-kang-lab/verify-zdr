"""Exercise the serial socket boundary with enrolled loopback pairs."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import socket
from threading import Event
import unittest

from serial_v2_schedule import Ending, OperationPending, ScheduleStopped
from serial_v2_sockets import Leg, Method, Prefix, Request, Return, SerialSockets


class EnteredSocket(socket.socket):
    def __init__(self, original, entered):
        super().__init__(fileno=original.detach())
        self.entered = entered

    def recv(self, demand):
        self.entered.set()
        return super().recv(demand)


class HeldReturnSocket(socket.socket):
    def __init__(self, original, returned, finish):
        super().__init__(fileno=original.detach())
        self.returned = returned
        self.finish = finish

    def recv(self, demand):
        return self.hold(super().recv(demand))

    def send(self, offered):
        return self.hold(super().send(offered))

    def hold(self, result):
        self.returned.set()
        if not self.finish.wait(3):
            raise TimeoutError("test did not release the socket return")
        return result


class InterruptedSocket(socket.socket):
    calls = 0

    def recv(self, demand):
        self.calls += 1
        raise InterruptedError("fixture interrupted its only receive")


class ZeroSendSocket(socket.socket):
    calls = 0

    def send(self, offered):
        self.calls += 1
        return 0


class SerialSocketsTest(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.client, self.client_peer = self.pair()
        self.relay, self.relay_peer = self.pair()

    def pair(self):
        sockets = socket.socketpair()
        return tuple(self.stack.enter_context(stream) for stream in sockets)

    def socket_context(self, stream):
        return self.stack.enter_context(stream)

    def test_short_returns_and_eof_keep_original_bytes_and_order(self):
        self.relay.setblocking(False)
        self.relay.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 4096)
        serial = SerialSockets("epoch", 5, self.client, self.relay)
        self.client_peer.sendall(b"short")
        self.assertEqual(serial.recv(Leg.CLIENT, 8), b"short")
        offered = bytes(range(256)) * 2048
        count = serial.send(Leg.RELAY, offered)
        self.assertGreater(count, 0)
        self.assertLess(count, len(offered))
        self.assertEqual(self.relay_peer.recv(len(offered)), offered[:count])
        self.client_peer.shutdown(socket.SHUT_WR)
        self.assertEqual(serial.recv(Leg.CLIENT, 2), b"")
        cut = serial.stop()
        self.assertEqual(cut, Prefix("epoch", 5, (
            Return(Request(0, Leg.CLIENT, Method.RECEIVE, 8), b"short", None),
            Return(Request(1, Leg.RELAY, Method.SEND, len(offered)), offered[:count], None),
            Return(Request(2, Leg.CLIENT, Method.RECEIVE, 2), b"", None),
        ), None, Ending.STOPPED))
        self.assertEqual([row.count for row in cut.returned], [5, count, 0])
        self.assertEqual((self.client.fileno(), self.relay.fileno()), (-1, -1))

    def test_other_leg_cannot_run_and_late_bytes_stay_uncommitted(self):
        entered = Event()
        client = self.socket_context(EnteredSocket(self.client, entered))
        client.settimeout(3)
        self.relay_peer.setblocking(False)
        serial = SerialSockets("epoch", 7, client, self.relay)
        self.assertEqual(serial.send(Leg.RELAY, b"before"), 6)
        self.assertEqual(self.relay_peer.recv(6), b"before")
        with ThreadPoolExecutor(max_workers=1) as worker:
            blocked = worker.submit(serial.recv, Leg.CLIENT, 8)
            self.assertTrue(entered.wait(2))
            with self.assertRaises(OperationPending):
                serial.send(Leg.RELAY, b"denied")
            with self.assertRaises(BlockingIOError):
                self.relay_peer.recv(6)
            self.assertGreaterEqual(client.fileno(), 0)
            self.assertGreaterEqual(self.relay.fileno(), 0)
            stopped = serial.stop()
            self.assertEqual(stopped, Prefix("epoch", 7, (
                Return(Request(0, Leg.RELAY, Method.SEND, 6), b"before", None),
            ), Request(1, Leg.CLIENT, Method.RECEIVE, 8), Ending.STOPPED))
            with self.assertRaises(ScheduleStopped):
                blocked.result(timeout=2)
        self.assertEqual(serial.snapshot(), stopped)
        self.assertEqual(serial.stop(), stopped)
        self.assertEqual((client.fileno(), self.relay.fileno()), (-1, -1))
        self.assertEqual(self.relay_peer.recv(6), b"")
        with self.assertRaises(ScheduleStopped):
            serial.recv(Leg.CLIENT, 8)

    def test_native_bytes_returned_before_stop_remain_uncommitted(self):
        returned, finish = Event(), Event()
        client = self.socket_context(HeldReturnSocket(self.client, returned, finish))
        client.settimeout(3)
        serial = SerialSockets("epoch", 5, client, self.relay)
        self.client_peer.sendall(b"reached")
        with ThreadPoolExecutor(max_workers=1) as worker:
            call = worker.submit(serial.recv, Leg.CLIENT, 8)
            try:
                self.assertTrue(returned.wait(2))
                cut = serial.stop()
            finally:
                finish.set()
            with self.assertRaises(ScheduleStopped):
                call.result(timeout=2)
        self.assertEqual(cut, Prefix("epoch", 5, (), Request(0, Leg.CLIENT, Method.RECEIVE, 8), Ending.STOPPED))
        self.assertEqual(serial.snapshot(), cut)

    def test_stop_cannot_retract_bytes_already_sent_to_peer(self):
        returned, finish = Event(), Event()
        relay = self.socket_context(HeldReturnSocket(self.relay, returned, finish))
        relay.settimeout(3)
        self.relay_peer.settimeout(2)
        serial = SerialSockets("epoch", 6, self.client, relay)
        with ThreadPoolExecutor(max_workers=1) as worker:
            call = worker.submit(serial.send, Leg.RELAY, b"sent")
            try:
                self.assertTrue(returned.wait(2))
                self.assertEqual(self.relay_peer.recv(4), b"sent")
                cut = serial.stop()
            finally:
                finish.set()
            with self.assertRaises(ScheduleStopped):
                call.result(timeout=2)
        self.assertEqual(cut, Prefix("epoch", 6, (), Request(0, Leg.RELAY, Method.SEND, 4), Ending.STOPPED))
        self.assertEqual(serial.snapshot(), cut)

    def test_socket_timeout_retires_across_both_legs(self):
        self.client.settimeout(0.01)
        serial = SerialSockets("epoch", 2, self.client, self.relay)
        with self.assertRaises(TimeoutError):
            serial.recv(Leg.CLIENT, 8)
        terminal = serial.stop()
        self.assertEqual(terminal.returned, (Return(Request(0, Leg.CLIENT, Method.RECEIVE, 8), None, Ending.TIMEOUT),))
        self.assertIsNone(terminal.returned[0].count)
        self.assertIsNone(terminal.outstanding)
        self.assertEqual((self.client.fileno(), self.relay.fileno()), (-1, -1))
        with self.assertRaises(ScheduleStopped):
            serial.send(Leg.RELAY, b"denied")

    def test_broken_peer_and_surfaced_interruption_end_once(self):
        serial = SerialSockets("epoch", 3, self.client, self.relay)
        self.relay_peer.close()
        with self.assertRaises(BrokenPipeError):
            serial.send(Leg.RELAY, b"failed")
        self.assertEqual(serial.snapshot().returned,
                         (Return(Request(0, Leg.RELAY, Method.SEND, 6), None, Ending.FAILED),))
        self.assertEqual((self.client.fileno(), self.relay.fileno()), (-1, -1))

        first, second = self.pair()
        client = self.socket_context(InterruptedSocket(fileno=first.detach()))
        interrupted = SerialSockets("next epoch", 3, client, second)
        with self.assertRaises(InterruptedError):
            interrupted.recv(Leg.CLIENT, 8)
        with self.assertRaises(ScheduleStopped):
            interrupted.recv(Leg.CLIENT, 8)
        self.assertEqual(client.calls, 1)
        self.assertEqual((client.fileno(), second.fileno()), (-1, -1))
        self.assertEqual(interrupted.snapshot().returned,
                         (Return(Request(0, Leg.CLIENT, Method.RECEIVE, 8), None, Ending.INTERRUPTED),))

    def test_duplicate_underlying_socket_does_not_create_two_legs(self):
        duplicate = self.socket_context(self.client.dup())
        with self.assertRaisesRegex(ValueError, "distinct sockets"):
            SerialSockets("epoch", 0, self.client, duplicate)

    def test_zero_send_is_a_terminal_no_progress_failure(self):
        relay = self.socket_context(ZeroSendSocket(fileno=self.relay.detach()))
        serial = SerialSockets("epoch", 3, self.client, relay)
        with self.assertRaisesRegex(ValueError, "no valid progress"):
            serial.send(Leg.RELAY, b"offered")
        self.assertEqual(serial.snapshot(), Prefix("epoch", 3, (
            Return(Request(0, Leg.RELAY, Method.SEND, 7), None, Ending.FAILED),
        ), None, Ending.FAILED))
        self.assertEqual((self.client.fileno(), relay.fileno()), (-1, -1))
        with self.assertRaises(ScheduleStopped):
            serial.send(Leg.RELAY, b"retry")
        self.assertEqual(relay.calls, 1)


if __name__ == "__main__":
    unittest.main()
