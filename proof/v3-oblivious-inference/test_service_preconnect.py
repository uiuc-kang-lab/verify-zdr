from contextlib import nullcontext
from pathlib import Path
import os
import socket
import tempfile
import unittest
from unittest.mock import MagicMock, patch

from late_input_control import PROFILE
import recipient_pair_host as host


class ServicePreconnect(unittest.TestCase):
    def exercise(self, fail=False):
        report = {"input_boundary": PROFILE, "service_connect_profile": "before-proxy-birth-v1"}
        order = []
        class ServiceSocket(socket.socket):
            def getpeername(self):
                return (8, 5000)

        raw, other = socket.socketpair()
        upstream = ServiceSocket(fileno=raw.detach())
        control, caller = socket.socketpair()

        def connect(cid, port, deadline):
            order.append(("connect", cid, port))
            if cid == 9:
                return control
            if fail:
                raise TimeoutError("service unavailable")
            return upstream

        def proxy(listener, sid, gid, deadline, out, report, *, upstream):
            self.assertIsNotNone(report.get("input_proxy_tid"))
            self.assertGreaterEqual(upstream.fileno(), 0)
            upstream.sendall(b"s")

        def exchange(sock, out, report):
            order.append(("exchange",))
            self.assertEqual(other.recv(1), b"s")

        with upstream, other, control, caller, tempfile.TemporaryDirectory() as tmp:
            other.settimeout(2)
            listener = MagicMock()
            with patch.object(host.socket, "socket", return_value=listener), \
                 patch.object(host, "pair", return_value=nullcontext((8, 9))), \
                 patch.object(host, "connect", side_effect=connect), patch.object(host, "proxy", side_effect=proxy):
                args = (None, None, {}, [], 512, Path(tmp)/"out", 10, report, 5123, exchange)
                if fail:
                    with self.assertRaisesRegex(TimeoutError, "service unavailable"):
                        host.run_exchange(*args)
                    self.assertNotIn("input_proxy_tid", report)
                    self.assertEqual(order, [("connect", 9, 5123), ("connect", 8, 5000)])
                else:
                    host.run_exchange(*args)
                    self.assertEqual(order, [("connect", 9, 5123), ("connect", 8, 5000), ("exchange",)])
                    self.assertEqual(upstream.fileno(), -1)
                    self.assertEqual(report["service_connection_before_proxy"],
                                     {"cid": 8, "port": 5000, "pid": os.getpid()})

    def test_connect_precedes_exchange_and_socket_is_closed(self):
        self.exercise()

    def test_failed_connect_prevents_exchange(self):
        self.exercise(fail=True)

    def test_supplied_socket_is_used_and_peer_cid_is_checked(self):
        listener = MagicMock()
        peer = MagicMock()
        service = MagicMock()
        peer.__enter__.return_value = peer
        listener.accept.return_value = (peer, (99, 5110))
        with patch.object(host, "connect", side_effect=AssertionError("unexpected reconnect")), \
             patch.object(host, "frame", side_effect=EOFError("test reached peer read")):
            with self.assertRaisesRegex(ValueError, "addressed guest"):
                host.proxy(listener, 8, 9, 10, None, {}, upstream=service)
            service.settimeout.assert_not_called()
            listener.accept.return_value = (peer, (9, 5110))
            with self.assertRaisesRegex(EOFError, "test reached peer read"):
                host.proxy(listener, 8, 9, 10, None, {}, upstream=service)
            service.settimeout.assert_called_once()
