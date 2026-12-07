"""Check relay attribution against owned local subprocesses and sockets."""
from contextlib import ExitStack
import hashlib
import os
from pathlib import Path
import socket
import subprocess
import sys
import time
import unittest

from guard import RelayCustody

FIXTURE = r"""
import os
import socket
import sys
with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
    listener.bind(("127.0.0.1", 0))
    listener.listen()
    print(listener.getsockname()[1], flush=True)
    held = []
    for line in sys.stdin:
        if line == "accept\n":
            peer, _ = listener.accept()
            held.append(peer)
            print("accepted", flush=True)
        elif line == "replace\n":
            peer = held.pop()
            keep = peer.dup()
            target = peer.fileno()
            peer.close()
            fd = os.open(os.devnull, os.O_RDONLY)
            if fd != target:
                os.dup2(fd, target)
                os.close(fd)
            held.append(keep)
            print("replaced", flush=True)
        elif line == "exec\n":
            for peer in held:
                os.set_inheritable(peer.fileno(), True)
            os.execv("/bin/sleep", ["/bin/sleep", "10"])
        elif line == "stop\n":
            break
    for peer in held:
        peer.close()
"""


class RelayGuardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.digest = hashlib.sha256(Path(sys.executable).read_bytes()).hexdigest()

    def setUp(self):
        self.resources = ExitStack()
        self.addCleanup(self.resources.close)

    def relay(self, connect=True):
        process = subprocess.Popen([sys.executable, "-B", "-c", FIXTURE], stdin=subprocess.PIPE,
                                   stdout=subprocess.PIPE, text=True)
        self.resources.callback(self.discard, process)
        pidfd = os.pidfd_open(process.pid)
        self.resources.callback(os.close, pidfd)
        port = int(process.stdout.readline())
        if connect:
            stream = self.resources.enter_context(socket.create_connection(("127.0.0.1", port), 2))
            self.command(process, "accept", "accepted")
            return process, pidfd, stream
        return process, pidfd, None

    @staticmethod
    def discard(process):
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
        process.stdin.close()
        process.stdout.close()

    def command(self, process, message, reply):
        process.stdin.write(message + "\n")
        process.stdin.flush()
        self.assertEqual(process.stdout.readline().strip(), reply)

    def hold(self, process, pidfd, stream):
        return self.resources.enter_context(RelayCustody(
            stream, pid=process.pid, pidfd=pidfd, expected_sha256=self.digest))

    def test_exact_live_process_peer_and_executable(self):
        process, pidfd, stream = self.relay()
        with self.hold(process, pidfd, stream) as guard:
            binding = guard.check(stream)
            self.assertEqual(binding.local_fd, stream.fileno())
            self.assertEqual(binding.local_address, stream.getsockname())
            self.assertEqual(binding.relay_address, stream.getpeername())
            self.assertEqual(len(binding.relay_fds), 1)
            self.assertGreater(binding.relay_inode, 0)
        self.assertGreaterEqual(stream.fileno(), 0)
        os.fstat(pidfd)

    def test_namespace_socket_table_is_not_process_ownership(self):
        _, first_pidfd, stream = self.relay()
        other, pidfd, _ = self.relay(connect=False)
        with self.assertRaisesRegex(ValueError, "does not own"):
            self.hold(other, pidfd, stream)
        with self.assertRaisesRegex(ValueError, "pidfd belongs to another process"):
            self.hold(other, first_pidfd, stream)

    def test_replaced_descriptor_while_original_stream_survives(self):
        process, pidfd, stream = self.relay()
        guard = self.hold(process, pidfd, stream)
        original = guard.check(stream)
        self.command(process, "replace", "replaced")
        self.assertEqual(stream.getpeername(), original.relay_address)
        with self.assertRaisesRegex(ValueError, "binding changed"):
            guard.check(stream)

    def test_reconnection_and_exit_cannot_use_the_existing_binding(self):
        process, pidfd, stream = self.relay()
        guard = self.hold(process, pidfd, stream)
        next_stream = self.resources.enter_context(socket.create_connection(stream.getpeername(), 2))
        self.command(process, "accept", "accepted")
        with self.assertRaisesRegex(ValueError, "binding changed"):
            guard.check(next_stream)
        process.stdin.write("stop\n")
        process.stdin.flush()
        self.assertEqual(process.wait(timeout=2), 0)
        with self.assertRaisesRegex(ValueError, "no longer live"):
            guard.check(stream)

    def test_bad_binary_pin_fails_before_a_binding_exists(self):
        process, pidfd, stream = self.relay()
        with self.assertRaisesRegex(ValueError, "authorized pin"):
            RelayCustody(stream, pid=process.pid, pidfd=pidfd, expected_sha256="0" * 64)

    def test_same_process_with_a_new_executable_is_rejected(self):
        process, pidfd, stream = self.relay()
        guard = self.hold(process, pidfd, stream)
        process.stdin.write("exec\n")
        process.stdin.flush()
        executing = Path(f"/proc/{process.pid}/exe")
        deadline = time.monotonic() + 2
        while not executing.samefile("/bin/sleep"):
            if time.monotonic() >= deadline:
                self.fail("fixture did not replace its executable")
            time.sleep(0.002)
        self.assertIsNone(process.poll())
        stream.getpeername()
        with self.assertRaisesRegex(ValueError, "relay executable changed"):
            guard.check(stream)


if __name__ == "__main__":
    unittest.main()
