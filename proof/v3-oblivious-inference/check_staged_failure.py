"""Exercise the pinned client's missing-offer exit through the staged recipient pipe."""
import argparse
import hashlib
import os
import json
from pathlib import Path
import select
import socket
import subprocess
import sys
import time

from blocked_output import StagedOutput
from development_profiles import TIMED_POLL_POLICY, TIMED_REQUEST_CLIENT


class Peer:
    def __init__(self, conn):
        self.conn = conn
        self.origin = time.monotonic_ns()
        self.log = self
        self.rows = []

    def elapsed_ns(self):
        return time.monotonic_ns() - self.origin

    def settimeout(self, timeout):
        self.conn.settimeout(timeout)

    def recv(self, n):
        before = self.elapsed_ns()
        data = self.conn.recv(n)
        self.rows.append(["client_loopback", "recv", n, len(data), before, self.elapsed_ns()])
        return data


def empty_or_failed_control(exit_code, private_bytes, public_eof=False):
    # Both controls retire before release. A failed child may have already
    # produced partial stdout; an empty successful child may publish zero bytes.
    with StagedOutput(public_eof=public_eof) as output:
        sender, receiver = socket.socketpair()
        with sender, receiver:
            sender.shutdown(socket.SHUT_WR)
            child_code = "import sys; sys.stdout.buffer.write(bytes(int(sys.argv[1]))); sys.exit(int(sys.argv[2]))"
            with subprocess.Popen([sys.executable, "-c", child_code, str(private_bytes), str(exit_code)],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
                report = {}
                answer, errors = output.collect(child, Peer(receiver), time.monotonic()+10, report)
    s = report["staged_output"]
    if (answer or errors or child.returncode != exit_code or s["write_attempted"] != (exit_code == 0)
            or s["before"][:2] != [0, 0] or s["after"][:2] != [0, 0]
            or s["final"][:2] != [0, select.POLLHUP]):
        raise ValueError("control diverged from empty recipient history")
    return dict(exit_code=exit_code, private_stdout_bytes=private_bytes, write_attempted=s["write_attempted"],
                recipient_bytes=len(answer), probe_results=[s[name][:2] for name in ("before","after","final")])


def check(client, policy, public_eof=False):
    client_hash = hashlib.sha256(client.read_bytes()).hexdigest()
    policy_hash = hashlib.sha256(policy.read_bytes()).hexdigest()
    if (client_hash, policy_hash) != (TIMED_REQUEST_CLIENT, TIMED_POLL_POLICY):
        raise ValueError("different client or policy")
    with socket.socket() as server, StagedOutput(public_eof=public_eof) as output:
        server.bind(("127.0.0.1", 0))
        server.listen(1)
        server.settimeout(10)
        with subprocess.Popen([client, policy, f"127.0.0.1:{server.getsockname()[1]}", "2"],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(b"hello")
                child.stdin.close()
                child.stdin = None
                conn, _ = server.accept()
                with conn:
                    conn.settimeout(10)
                    with conn.makefile("rb", buffering=0) as stream:
                        # Receive the complete four-byte length and 32-byte challenge.
                        challenge = bytearray()
                        while len(challenge) < 36:
                            data = stream.read(36 - len(challenge))
                            if not data:
                                raise ValueError("short challenge")
                            challenge.extend(data)
                    if challenge[:4] != (32).to_bytes(4, "big"):
                        raise ValueError("unexpected challenge frame")
                    # The offer is still withheld. The child cannot have
                    # authenticated or computed a response at this cut.
                    if child.poll() is not None:
                        raise ValueError("client retired before the peer cut")
                    fd = output.reader.fileno()
                    poller = select.poll()
                    poller.register(fd, select.POLLIN)
                    if poller.poll(0):
                        raise ValueError("recipient pipe ready before offer")
                    os.set_blocking(fd, False)
                    try:
                        try:
                            os.read(fd, 1)
                        except BlockingIOError:
                            pass
                        else:
                            raise ValueError("expected open empty pipe before offer")
                    finally:
                        os.set_blocking(fd, True)
                    conn.shutdown(socket.SHUT_WR)
                    report = {}
                    peer = Peer(conn)
                    answer, _ = output.collect(child, peer, time.monotonic()+10, report)
                    if public_eof and report["staged_output"]["armed_ns"] != peer.rows[-1][5]:
                        raise ValueError("failed client used a different EOF anchor")
            finally:
                if child.poll() is None:
                    child.kill()
    s = report["staged_output"]
    if (child.returncode == 0 or answer or s["write_attempted"] or s["before"][:2] != [0, 0] or s["after"][:2] != [0, 0]
            or s["final"][:2] != [0, select.POLLHUP]
            or not s["staged_ns"] <= s["before"][2] < s["target_ns"] <= s["write_ns"][0]
            or not s["after"][2] < s["close_target_ns"] <= s["close_ns"][0]):
        raise ValueError("failed client produced a different recipient history")
    return dict(client_sha256=client_hash, policy_sha256=policy_hash, cut="peer closed before offer",
                challenge_bytes=32, pre_offer_read="EAGAIN", pre_offer_poll_events=[], exit_code=child.returncode, recipient_bytes=len(answer), **report,
                controls=[empty_or_failed_control(1, 6, public_eof), empty_or_failed_control(0, 0, public_eof)])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--public-eof", action="store_true")
    cli.add_argument("client", type=Path)
    cli.add_argument("policy", type=Path)
    print(json.dumps(check(**vars(cli.parse_args())), indent=2))
