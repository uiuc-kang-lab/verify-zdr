"""Test real harmless descriptor custody and the connected VSOCK record logic."""
from contextlib import contextmanager
import errno
import os
import socket
import subprocess
import sys
import unittest
from unittest.mock import patch

import peer


class DescriptorTest(unittest.TestCase):
    def test_owned_child_preserves_actual_socket_descriptor_and_cookie(self):
        local, inherited = socket.socketpair()
        with local, inherited:
            fd = inherited.fileno()
            with subprocess.Popen([sys.executable, "-B", "-c", "import sys; sys.stdin.buffer.read()"],
                                  stdin=subprocess.PIPE, pass_fds=(fd,)) as child:
                pidfd = os.pidfd_open(child.pid)
                try:
                    with peer.RelayDescriptors(child.pid, pidfd) as descriptors:
                        inode = os.fstat(fd).st_ino
                        self.assertEqual(descriptors.sockets()[fd], inode)
                        with descriptors.duplicate(fd, inode) as copied:
                            self.assertEqual(copied.getsockopt(socket.SOL_SOCKET, socket.SO_DOMAIN), socket.AF_UNIX)
                            self.assertEqual(peer.cookie(copied.fileno()), peer.cookie(fd))
                        self.assertEqual(copied.fileno(), -1)
                        self.assertGreaterEqual(inherited.fileno(), 0)
                        with self.assertRaisesRegex(ValueError, "descriptor changed"):
                            with descriptors.duplicate(fd, inode + 1):
                                self.fail("accepted a different inode")
                    with self.assertRaisesRegex(ValueError, "another authorized relay"):
                        peer.RelayDescriptors(os.getpid(), pidfd)
                finally:
                    os.close(pidfd)
                    child.stdin.close()
                    child.wait(timeout=2)

    def test_real_unconnected_vsock_never_yields_peer_evidence(self):
        try:
            stream = socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM)
        except OSError as error:
            self.skipTest(f"VSOCK family is unavailable on this test host: {error.errno}")
        with stream:
            self.assertIsNone(peer.read_connected(stream))
            self.assertGreater(peer.cookie(stream.fileno()), 0)


class Samples:
    def __init__(self, sockets, samples, after=None):
        self._sockets = sockets
        self.samples = samples
        self._after = sockets if after is None else after
        self._reads = 0
        self.active = False
        self.seen = []

    def sockets(self):
        result = self._sockets if self._reads == 0 else self._after
        self._reads += 1
        return result

    @contextmanager
    def duplicate(self, fd, inode):
        if self.active:
            raise AssertionError("previous duplicate still held")
        self.active = True
        self.seen.append((fd, inode))
        try:
            yield self.samples[fd]
        finally:
            self.active = False


class VsockReplyTest(unittest.TestCase):
    selected = peer.SocketSample((7, 19), 41, (3, 24000), (34, 5000))

    def sample(self, descriptors, endpoint=(34, 5000)):
        with patch.object(peer, "read_connected", side_effect=lambda reply: reply):
            return peer.sample_peer(descriptors, endpoint)

    def test_owned_aliases_keep_exact_peer_local_and_cookie(self):
        table = Samples({4: 10, 8: 19, 9: 19}, {4: None, 8: self.selected, 9: self.selected})
        self.assertEqual(self.sample(table), peer.Binding(self.selected, (8, 9)))
        self.assertEqual(table.seen, [(4, 10), (8, 19), (9, 19)])
        self.assertFalse(table.active)

    def test_rejects_wrong_expected_peer_and_ambiguous_stream(self):
        table = Samples({8: 19}, {8: self.selected})
        with self.assertRaisesRegex(ValueError, "actual VSOCK peer differs"):
            self.sample(table, (33, 5000))
        extra = peer.SocketSample((7, 20), 42, (3, 24001), (50, 5000))
        table = Samples({8: 19, 9: 20}, {8: self.selected, 9: extra})
        with self.assertRaisesRegex(ValueError, "one unambiguous"):
            self.sample(table)
        self.assertFalse(table.active)

    def test_rejects_changed_inode_cookie_and_missing_alias(self):
        changed = peer.SocketSample(self.selected.identity, 42, self.selected.local, self.selected.peer)
        cases = [
            (Samples({8: 19, 9: 19}, {8: self.selected, 9: changed}), "aliases report different"),
            (Samples({8: 19, 9: 19}, {8: self.selected, 9: None}), "alias has no matching"),
            (Samples({8: 30}, {8: self.selected}), "aliases report different"),
        ]
        for table, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.sample(table)

    def test_descriptor_change_during_observation_is_rejected(self):
        table = Samples({8: 19}, {8: self.selected}, after={8: 19, 9: 27})
        with self.assertRaisesRegex(ValueError, "changed during sampling"):
            self.sample(table)

    def test_read_connected_uses_kernel_tuple_and_boundaries(self):
        local, other = socket.socketpair()
        with local, other:
            class MockedVsock:
                def fileno(self):
                    return local.fileno()

                def getsockopt(self, _level, option):
                    return {socket.SO_TYPE: socket.SOCK_STREAM, socket.SO_DOMAIN: socket.AF_VSOCK}[option]

                def getpeername(self):
                    return (34, 5000)

                def getsockname(self):
                    return (3, 24000)

            expected = peer.SocketSample((os.fstat(local.fileno()).st_dev, os.fstat(local.fileno()).st_ino),
                                         peer.cookie(local.fileno()), (3, 24000), (34, 5000))
            self.assertEqual(peer.read_connected(MockedVsock()), expected)
            with patch.object(MockedVsock, "getpeername", return_value=(34, -1)):
                with self.assertRaisesRegex(ValueError, "invalid kernel VSOCK endpoint"):
                    peer.read_connected(MockedVsock())
            with patch.object(MockedVsock, "getpeername", side_effect=OSError(errno.ENOTCONN, "fixture")):
                self.assertIsNone(peer.read_connected(MockedVsock()))


if __name__ == "__main__":
    unittest.main()
