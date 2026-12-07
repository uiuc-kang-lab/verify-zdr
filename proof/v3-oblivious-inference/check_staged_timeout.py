"""Exercise a live child across the post-EOF collection timeout."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import select
import socket
import subprocess
import sys
import time

from blocked_output import StagedOutput
from check_staged_failure import Peer


def watch(fd, clock):
    poller = select.poll()
    poller.register(fd, select.POLLIN)
    initial = poller.poll(350)
    open_ns = clock()
    closed = poller.poll(5_000)
    hup_ns = clock()
    if initial or closed != [(fd, select.POLLHUP)]:
        raise ValueError("concurrent recipient observed unexpected data or closure")
    return open_ns, hup_ns


def check():
    # Hold the child alive past closure. It successfully exits only after
    # the parent has checked the recipient and independently released it.
    program = """import os, sys
os.write(1, b'staged')
os.write(2, b'diagnostic')
os.read(int(sys.argv[1]), 1)
os.write(1, b'late')
"""
    waiter, release = os.pipe()
    sender, receiver = socket.socketpair()
    with os.fdopen(waiter, "rb") as gate, os.fdopen(release, "wb", buffering=0) as release_gate, sender, receiver:
        with subprocess.Popen([sys.executable, "-c", program, str(gate.fileno())], pass_fds=(gate.fileno(),),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            try:
                if not select.select([child.stderr], [], [], 10)[0]:
                    raise TimeoutError("control child did not stage both streams")
                with StagedOutput(public_eof=True) as output, ThreadPoolExecutor(max_workers=1) as pool:
                    peer = Peer(receiver)
                    observer = pool.submit(watch, output.reader.fileno(), peer.elapsed_ns)
                    sender.shutdown(socket.SHUT_WR)
                    report = {}
                    try:
                        output.collect(child, peer, time.monotonic()+0.1, report)
                    except subprocess.TimeoutExpired as exc:
                        if exc.output is not None or exc.stderr is not None or exc.__context__ is not None:
                            raise ValueError("partial child output escaped through timeout")
                    else:
                        raise ValueError("collection did not report its timeout")
                    stage = report["staged_output"]
                    open_ns, hup_ns = observer.result()
                    if (not stage["staged_ns"] <= open_ns < stage["target_ns"]
                            or not stage["close_target_ns"] <= hup_ns
                            or not stage["collection_timed_out"] or stage["write_attempted"]
                            or stage["armed_ns"] != peer.rows[-1][5]
                            or stage["target_ns"] != stage["armed_ns"] + 1_000_000_000
                            or stage["close_target_ns"] != stage["armed_ns"] + 1_100_000_000
                            or not stage["armed_ns"] <= stage["staged_ns"] <= stage["before"][2]
                            or not stage["before"][2] < stage["target_ns"] <= stage["write_ns"][0]
                            or not stage["write_ns"][1] <= stage["after"][2] < stage["close_target_ns"] <= stage["close_ns"][0]
                            or stage["before"][:2] != [0, 0] or stage["after"][:2] != [0, 0]
                            or stage["final"][:2] != [0, select.POLLHUP] or output.reader.read() != b""
                            or child.poll() is not None):
                        raise ValueError("timeout diverged from the padded empty-output path")
                    release_gate.write(b"x")
                    stdout, stderr = child.communicate(timeout=10)
                    if (stdout, stderr, child.returncode, output.reader.read()) != (b"stagedlate", b"diagnostic", 0, b""):
                        raise ValueError("late completion changed the recipient result or child control")
            finally:
                if child.poll() is None:
                    child.kill()
    return dict(child_exit=child.returncode, child_stdout_bytes=len(stdout), child_stderr_bytes=len(stderr),
                recipient_bytes=0, child_alive_at_recipient_eof=True,
                concurrent_reader=dict(empty_open_ns=open_ns, hangup_ns=hup_ns), **report)


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
