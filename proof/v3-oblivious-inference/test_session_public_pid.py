from contextlib import ExitStack, nullcontext
from pathlib import Path
import os
import socket
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import session


class PublicCapturePid(unittest.TestCase):
    def test_notification_archivers_do_not_read_private_summary(self):
        for digest in (session.PADDED_NOTIFICATION_CLIENT, session.PREARMED_CLIENT):
            with self.subTest(digest=digest), tempfile.TemporaryDirectory() as tmp, ExitStack() as scope:
                root = Path(tmp)
                out = root / "out"
                client, policy = root / "client", root / "policy"
                policy.write_text("{}")
                # Observe a real child and return its PID separately from all reports.
                client.write_text(f"#!{sys.executable}\n" + """
import socket, sys
host, port = sys.argv[2].split(":")
with socket.create_connection((host, int(port)), 3) as peer:
    peer.sendall(b"x")
    assert peer.recv(1) == b"y"
print("Hello!", end="")
""")
                client.chmod(0o700)
                scope.enter_context(patch.object(sys, "path", [str(session.BASE), *sys.path]))
                import capture
                padded = digest == session.PADDED_NOTIFICATION_CLIENT
                actual = session.native.sha(client)
                scope.enter_context(patch.object(session, "PADDED_NOTIFICATION_CLIENT" if
                    padded else "PREARMED_CLIENT", actual))
                scope.enter_context(patch.object(session, "CHECKPOINT_CLIENTS", (actual,)))
                if not padded:
                    scope.enter_context(patch.object(session, "PREARMED_REAL_CLIENTS", (actual,)))
                scope.enter_context(patch.object(session, "PROFILES", [SimpleNamespace(client=actual, policy=session.native.sha(policy))]))
                scope.enter_context(patch.object(capture.dev, "padded", capture.dev.padded))
                scope.enter_context(patch.object(capture.dev.observer, "_accept_child",
                                                 side_effect=lambda listener, *_: listener.accept()[0]))
                observer = SimpleNamespace(env=os.environ.copy(), deadline=time.monotonic_ns()+5_000_000_000,
                                           result=lambda _: {"bit": 1})
                scope.enter_context(patch("checkpoint_observer.CheckpointObserver", return_value=nullcontext(observer)))
                relay = scope.enter_context(socket.socket())
                relay.bind(("127.0.0.1", 0))
                relay.listen(1)
                def forward(peer, *_):
                    self.assertEqual(peer.stream.recv(1), b"x")
                    peer.stream.sendall(b"y")
                scope.enter_context(patch.object(capture.dev, "forward", side_effect=forward))
                seen = []
                def watch(pid, *_):
                    seen.append(pid)
                    (root/f"checkpoint.sleep.{pid}").write_bytes(b"public sleep trace")
                    return Mock()
                module = "notification_trace" if padded else "prearmed_trace"
                scope.enter_context(patch(f"{module}.entry_watcher", side_effect=watch))
                archived = scope.enter_context(patch("prearmed_trace.archive"))
                original_open = Path.open
                def guarded_open(path, mode="r", *args, **kwargs):
                    if path == out/"summary.json" and "w" not in mode:
                        self.fail("archive reopened private report")
                    return original_open(path, mode, *args, **kwargs)
                scope.enter_context(patch.object(Path, "open", guarded_open))
                session.observe(client, policy, relay.getsockname()[1], out, checkpoint="ready")
                pid, = seen
                if module == "notification_trace":
                    self.assertEqual((out/f"checkpoint.sleep.{pid}").read_bytes(), b"public sleep trace")
                else:
                    archived.assert_called_once_with(root/f"checkpoint.timer.{pid}", out)
