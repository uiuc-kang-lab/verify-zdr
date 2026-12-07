"""Retain one non-writing descriptor until a public monotonic deadline."""
from contextlib import ExitStack
import os
import threading
import time

from public_deadline import PublicDeadline


AFTER_CUTOFF_NS = 1_000_000_000


class WriterRetirement:
    def __init__(self, cutoff, writer=None, *, absolute_wait=False, retain_until_deadline=False):
        self.target = cutoff + AFTER_CUTOFF_NS
        if retain_until_deadline and not absolute_wait:
            raise ValueError("guard retention requires an armed absolute deadline")
        self.retain_until_deadline = retain_until_deadline
        self.absolute_wait = absolute_wait
        self.writer = writer
        self.cancel = threading.Event()
        self.events = {"target_ns": self.target}
        self.resources = ExitStack()

    def __enter__(self):
        try:
            if self.writer is None:
                rd, wr = os.pipe()
                self.reader = self.resources.enter_context(os.fdopen(rd, "rb", buffering=0))
                self.writer = self.resources.enter_context(os.fdopen(wr, "wb", buffering=0))
            self.guard = self.resources.enter_context(os.fdopen(os.dup(self.writer.fileno()), "wb", buffering=0))
            self.events["acquired_ns"] = time.monotonic_ns()
            self.guard_fd = self.guard.fileno()
            if self.absolute_wait:
                self.timer = self.resources.enter_context(PublicDeadline(self.target))
            self.thread = threading.Thread(target=self.retire)
            self.thread.start()
            return self
        except BaseException:
            self.resources.close()
            raise

    def retire(self):
        if self.absolute_wait and not self.timer.wait():
            return
        while not self.absolute_wait:
            remaining = self.target - time.monotonic_ns()
            if remaining <= 0:
                break
            if self.cancel.wait(remaining / 1e9):
                return
        self.events["begin_ns"] = time.monotonic_ns()
        self.guard.close()
        self.events["end_ns"] = time.monotonic_ns()

    def finish(self):
        self.thread.join()
        if "end_ns" not in self.events:
            raise RuntimeError("writer retirement did not complete")
        return dict(self.events)

    def __exit__(self, *args):
        if self.retain_until_deadline:
            try:
                self.finish()
            finally:
                self.resources.close()
            return
        self.cancel.set()
        if self.absolute_wait and self.thread.is_alive():
            self.timer.cancel()
        self.thread.join()
        self.resources.close()


def check(events, cutoff, reads):
    if (not isinstance(events, dict) or set(events) != {"acquired_ns","target_ns","begin_ns","end_ns"}
            or any(type(t) is not int for t in events.values())
            or events["target_ns"] != cutoff + AFTER_CUTOFF_NS
            or not 0 <= events["acquired_ns"] <= reads.get("count_start_ns",reads["select_start_ns"])[0]
            or not max(events["target_ns"],events["acquired_ns"]) <= events["begin_ns"] <= events["end_ns"]
            or events["begin_ns"] > reads["final_writer_close_upper_ns"]):
        raise ValueError("invalid public writer retirement")
    return dict(events)
