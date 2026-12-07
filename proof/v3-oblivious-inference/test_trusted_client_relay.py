import ast
from contextlib import ExitStack
from pathlib import Path
import json
import socket
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import session
from trusted_client_relay import check_upstream_observer, configure_upstream, connect_upstream


class TrustedClientRelayTest(unittest.TestCase):
    def test_only_upstream_connection_changes_in_collector(self):
        source = (session.BASE / "capture.py").read_text()
        context = {}
        configured = configure_upstream(source, context, "relay.example.invalid", 8443)
        compile(configured, "capture.py", "exec")
        old = ast.parse(source)
        new = ast.parse(configured)
        calls = [node for node in ast.walk(new) if isinstance(node, ast.Call)
                 and isinstance(node.func, ast.Name) and node.func.id == "connect_upstream"]
        self.assertEqual(len(calls), 1)
        call, = calls
        self.assertEqual(ast.unparse(call), "connect_upstream(port, dev.observer._remaining(deadline), report)")
        original, = [node for node in ast.walk(old) if isinstance(node, ast.Call)
                     and ast.unparse(node.func) == "socket.create_connection"]
        call.func, call.args = original.func, original.args
        self.assertEqual(ast.dump(new), ast.dump(old))
        self.assertEqual(context["connect_upstream"].args, ("relay.example.invalid",))

    def test_connected_endpoints_and_clock_report_are_local_observations(self):
        report = {}
        with socket.socket() as relay:
            relay.bind(("127.0.0.1", 0))
            relay.listen(1)
            port = relay.getsockname()[1]
            with connect_upstream("127.0.0.1", port, 2, report) as upstream, relay.accept()[0] as peer:
                peer.sendall(b"x")
                self.assertEqual(upstream.recv(1), b"x")
                claimed = check_upstream_observer(json.loads(json.dumps(report["upstream_observer"])))
                self.assertEqual(claimed["tcp_local"], list(peer.getpeername()))
                self.assertEqual(claimed["tcp_peer"], list(peer.getsockname()))
                self.assertEqual(claimed["sample_clock_domain"], "observer-host")
                self.assertEqual(claimed["placement_evidence"], "operator-configured")
        self.assertEqual(upstream.fileno(), -1)
        for key, value in (("configured_port", 65536), ("configured_port", 0), ("configured_host", "192.0.2.1"),
                           ("monotonic_clock", "CLOCK_REALTIME"), ("placement_evidence", "attested"),
                           ("sample_clock_domain", "enclave-host"), ("tcp_local", ["127.0.0.1", True]),
                           ("tcp_peer", ["::1", port, 0, 0]), ("tcp_peer", ["127.0.0.1", 1 if port != 1 else 2])):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                check_upstream_observer(dict(claimed, **{key:value}))

    def test_observe_entry_routes_upstream_and_preserves_default(self):
        # A local test client and one-byte exchange exercise the production
        # routing entry point independently of enclave availability.
        import capture
        with tempfile.TemporaryDirectory() as directory, ExitStack() as handles:
            root = Path(directory)
            policy = root/"policy.json"
            policy.write_text("{}")
            child = root/"local-client"
            child.write_text(f"#!{sys.executable}\n" + """
import socket, sys
host, port = sys.argv[2].split(":")
assert host == "127.0.0.1"
with socket.create_connection((host, int(port)), 3) as stream:
    stream.sendall(b"q")
    assert stream.recv(1) == b"a"
print("Hello!", end="")
""")
            child.chmod(0o700)
            pins = SimpleNamespace(client=session.native.sha(child), policy=session.native.sha(policy))
            handles.enter_context(patch.object(session, "PROFILES", [pins]))
            handles.enter_context(patch.object(capture.dev, "padded", capture.dev.padded))
            handles.enter_context(patch.object(capture.dev.observer, "_accept_child",
                                               side_effect=lambda listener, *_: listener.accept()[0]))
            relay = handles.enter_context(socket.socket())
            relay.bind(("127.0.0.1", 0))
            relay.listen(1)
            port = relay.getsockname()[1]

            def fixture_forward(peer, upstream, *unused):
                upstream.stream.sendall(peer.stream.recv(1))
                with relay.accept()[0] as server:
                    self.assertEqual(server.recv(1), b"q")
                    server.sendall(b"a")
                peer.stream.sendall(upstream.stream.recv(1))

            handles.enter_context(patch.object(capture.dev, "forward", side_effect=fixture_forward))
            for label, host in (("default", None), ("explicit", "127.0.0.1")):
                output = root/label
                session.observe(child, policy, port, output, upstream_relay_host=host)
                summary = json.loads((output/"summary.json").read_bytes())
                self.assertEqual(summary["client_exit"], 0)
                if host is None:
                    self.assertNotIn("upstream_observer", summary)
                else:
                    self.assertEqual(check_upstream_observer(summary["upstream_observer"])["tcp_peer"],
                                     ["127.0.0.1", port])

    def test_ipv6_endpoint_and_connection_failure(self):
        record = dict(configured_host="relay.example.invalid", configured_port=8443,
                      tcp_local=["2001:db8::1", 3100, 0, 0], tcp_peer=["2001:db8::2", 8443, 0, 0],
                      sample_clock_domain="observer-host", monotonic_clock="CLOCK_MONOTONIC",
                      placement_evidence="operator-configured")
        self.assertEqual(check_upstream_observer(record), record)
        for host, port in (("",8443), (" relay",8443), ("relay",True), ("relay",0)):
            with self.subTest(host=host,port=port), self.assertRaises(ValueError):
                configure_upstream("", {}, host, port)
        report = {}
        with patch("socket.create_connection", side_effect=TimeoutError) as connect, self.assertRaises(TimeoutError):
            with connect_upstream("relay.example.invalid", 8443, 2, report):
                self.fail("failed connection entered forwarding")
        connect.assert_called_once_with(("relay.example.invalid", 8443), 2)
        self.assertEqual(report, {})
