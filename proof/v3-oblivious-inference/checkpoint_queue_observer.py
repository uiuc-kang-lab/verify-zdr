"""Hold a full checkpoint socket until a public gate, then observe the FIFO."""
from contextlib import ExitStack
import json
import re
import socket
import time

from checkpoint_observer import CheckpointObserver

GATE_DELAY = 2_000_000_000


def fill_queue(path, writers):
    count = 0
    while True:
        filler = writers.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM))
        filler.connect(str(path))
        filler.setblocking(False)
        before = count
        try:
            while True:
                filler.send(b"Q")
                count += 1
        except BlockingIOError:
            if count == before:
                return count


class GatedObserver(CheckpointObserver):
    # The queue diagnostic records a drained packet without signaling receipt.
    message = None

    def __enter__(self):
        self.writers = ExitStack()
        try:
            self.count = fill_queue(self.path, self.writers)
            return super().__enter__()
        except BaseException:
            self.writers.close()
            self.socket.close()
            self.path.unlink(missing_ok=True)
            raise

    def receive(self):
        gate = self.deadline + GATE_DELAY
        time.sleep(max(0, (gate-time.monotonic_ns())/10**9))
        # No receiver has drained a byte yet. Snapshot the kernel tracer
        # once at the gate, without waiting for the sender to arrive.
        trace = self.path.parent.parent / f"checkpoint.timer.{self.client_pid}"
        rows = trace.read_text().splitlines()
        m = re.fullmatch(r"write\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1", rows[-1])
        seen = time.monotonic_ns()
        first = time.monotonic_ns()
        for _ in range(self.count):
            if self.socket.recv(2) != b"Q":
                raise ValueError("unexpected checkpoint queue contents")
        data = self.socket.recv(2)
        self.message = (data, time.monotonic_ns())
        if not m:
            raise ValueError("sender write was not observed pending at gate")
        report = dict(client_pid=self.client_pid, queued=self.count, gate_ns=gate,
                      blocked_write_fd=int(m[1],16), seen_ns=seen, first_drain_start_ns=first)
        (self.path.parent/"checkpoint-queue.json").write_text(json.dumps(report,indent=2)+"\n")

    def result(self, expected):
        event = super().result(expected)
        if not (self.path.parent/"checkpoint-queue.json").is_file():
            raise ValueError("missing observation of the pending checkpoint write")
        return event

    def __exit__(self,*args):
        self.writers.close()
        super().__exit__(*args)

class FullDispatcherObserver(GatedObserver):
    """Keep the public queue full until the enrolled client has terminated."""
    def receive(self):
        # result() drains after child.communicate() observes process exit.
        pass

    def result(self,expected):
        self.thread.join()
        if expected is not None or self.count<=0:
            raise ValueError("expected a measured full-queue opportunity")
        self.socket.setblocking(False)
        drained_at=time.monotonic_ns()
        for _ in range(self.count):
            if self.socket.recv(2)!=b"Q":
                raise ValueError("unexpected dispatcher packet before filler drain")
        try:
            self.socket.recv(2)
        except BlockingIOError:
            evidence=dict(client_pid=self.client_pid,fillers=self.count,drained_at_ns=drained_at)
            (self.path.parent/"dispatcher-full.json").write_text(json.dumps(evidence,indent=2)+"\n")
            return dict(start_ns=self.start_ns,deadline_ns=self.deadline,bit=None,observed_ns=None)
        raise ValueError("notification present after full-queue send")
