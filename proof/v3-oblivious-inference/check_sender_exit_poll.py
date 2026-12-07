"""Observe the two readable exit masks on one credentialed notification sender."""
import json
import os
import select
import socket
import subprocess
import sys
from types import SimpleNamespace
from unittest.mock import patch

import checkpoint_observer
from notification_receiver import PASS_PIDFD, received_packet


def check():
    program = """
import socket, sys
with socket.socket(fileno=int(sys.argv[1])) as endpoint:
    endpoint.send(bytes([1]))
sys.stdin.buffer.read(1)
"""
    receiver, sender = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with receiver, sender:
        receiver.settimeout(5)
        receiver.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
        receiver.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
        with subprocess.Popen([sys.executable, "-c", program, str(sender.fileno())],
                              pass_fds=(sender.fileno(),), stdin=subprocess.PIPE) as child:
            try:
                with received_packet(receiver) as (data, _, pid, fd):
                    assert data == b"\x01" and pid == child.pid
                    enrolled = os.pidfd_open(child.pid)
                    try:
                        assert os.fstat(fd).st_ino == os.fstat(enrolled).st_ino
                    finally:
                        os.close(enrolled)
                    probe = select.poll()
                    probe.register(fd, select.POLLIN)
                    assert probe.poll(0) == []
                    child.stdin.close()

                    # Record the actual mask before the application's Boolean test.
                    calls = []
                    class Capture:
                        def register(self, descriptor, mask):
                            assert descriptor == fd and mask == select.POLLIN
                            self.poller = select.poll()
                            self.poller.register(descriptor, mask)

                        def poll(self, timeout):
                            assert timeout == 250_000
                            result = self.poller.poll(timeout)
                            assert len(result) == 1 and result[0][0] == fd
                            calls.append(result[0][1])
                            return result

                    with patch.object(checkpoint_observer, "select",
                                      SimpleNamespace(poll=Capture, POLLIN=select.POLLIN)):
                        assert checkpoint_observer.wait_for_sender_exit(fd)
                        assert child.wait(timeout=5) == 0
                        assert checkpoint_observer.wait_for_sender_exit(fd)
                    assert calls == [select.POLLIN, select.POLLIN | select.POLLHUP], calls
                    return dict(kernel=os.uname().release, architecture=os.uname().machine,
                                live=[], exited=calls[0], reaped=calls[1], request_ms=250_000)
            finally:
                child.stdin.close()


if __name__ == "__main__":
    print(json.dumps(check()))
