import socket
import unittest

from late_input_control import FLIGHTS, LateInput


class LateRelease(unittest.TestCase):
    def test_only_complete_ordered_forward_opens_control(self):
        a,b = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        with a,b:
            ctl = LateInput(a)
            ctl.activate()
            self.assertEqual(b.recv(99), b"S")
            b.setblocking(False)
            order = []
            def mark(digest):
                with self.assertRaises(BlockingIOError):
                    b.recv(99)
                order.append("cut")
            def read():
                self.assertEqual(order, ["cut"])
                order.append("read")
                return bytes(range(65))
            with self.assertRaisesRegex(ValueError, "order"):
                ctl.forwarded("second", b"", mark, read)
            for name in FLIGHTS:
                with self.assertRaises(BlockingIOError):
                    b.recv(99)
                ctl.forwarded(name, name.encode(), mark, read)
            self.assertEqual(order, ["cut","read"])
            self.assertEqual(b.recv(99), bytes(range(65)))
            self.assertEqual(b.recv(99), b"")
            ctl.forwarded("request", b"", mark, read)
            self.assertEqual(order, ["cut","read"])
