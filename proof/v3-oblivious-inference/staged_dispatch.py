"""Publish bounded dispatcher output once, after a public monotonic target."""
from contextlib import ExitStack, contextmanager
import errno
import fcntl
import io
import math
import os
import re
import select
import stat
import threading
import time

from checkpoint_observer import PUBLICATION_DELAY_NS, RECEIPT_POLL_NS
from dispatcher_reads import demand
from notification_receiver import readiness_byte
from writer_retirement import WriterRetirement
from public_deadline import PublicDeadline

PUBLICATION_AFTER_CUTOFF_NS = 500_000_000
LIMIT = 1024
# Linux F_LINUX_SPECIFIC_BASE + 8, absent from some Python fcntl builds.
GET_PIPE_SIZE = getattr(fcntl, "F_GETPIPE_SZ", 1032)
LEGACY_RECEIPT_GATE = "genuine-qualified-visible-v1"
RECEIPT_GATE = "paired-qualified-visible-v2"


class StagedDispatch:
    def __init__(self, cutoff, source=None, *, receipt=None, receipt_deadline=None, read_after_close=False, sender_observer=None, retain_guard=False, native_stage=False, completion_only=False):
        if (receipt is None) != (receipt_deadline is None):
            raise ValueError("receipt-gated output requires its capture deadline")
        if receipt is not None and receipt.delay_ns != PUBLICATION_DELAY_NS:
            raise ValueError("receipt-gated output requires the enrolled visibility gate")
        if read_after_close and receipt is None:
            raise ValueError("closed-pipe staging requires a bounded capture deadline")
        if sender_observer is not None and not read_after_close:
            raise ValueError("sender confirmation requires a closed decoder pipe")
        if completion_only and not native_stage:
            raise ValueError("completion-only reporting requires native staging")
        self.completion_only = completion_only
        self.native_stage = None
        if native_stage:
            if not read_after_close:
                raise ValueError("native stage requires a closed decoder pipe")
            from native_closed_stage import NativeClosedStage
            self.native_stage = NativeClosedStage()
        self.sender_observer = sender_observer
        self.read_after_close = read_after_close
        self.receipt = receipt
        self.receipt_deadline = receipt_deadline
        self.public = WriterRetirement(cutoff, absolute_wait=read_after_close, retain_until_deadline=retain_guard)
        self.target = cutoff + PUBLICATION_AFTER_CUTOFF_NS
        self.source = source
        self.resources = ExitStack()
        self.cancel = threading.Event()
        self.events = {"target_ns": self.target}
        if native_stage:
            from native_closed_stage import PIN
            self.events["native_stage_sha256"] = PIN
        self.error = None
        if self.receipt is not None:
            self.events["receipt_gate"] = RECEIPT_GATE

    def pipe(self):
        rd, wr = os.pipe()
        return (self.resources.enter_context(os.fdopen(rd, "rb", buffering=0)),
                self.resources.enter_context(os.fdopen(wr, "wb", buffering=0)))

    def __enter__(self):
        try:
            self.resources.enter_context(self.public)
            if self.source is None:
                self.source, self.writer = self.pipe()
            # Borrow the descriptor so each read goes directly into the bounded
            # stage buffer, even when the caller supplied a buffered stream.
            self.raw_source = self.resources.enter_context(io.FileIO(self.source.fileno(), "rb", closefd=False))
            if self.read_after_close and (not stat.S_ISFIFO(os.fstat(self.raw_source.fileno()).st_mode)
                    or fcntl.fcntl(self.raw_source.fileno(), GET_PIPE_SIZE) < LIMIT):
                raise ValueError("bounded decoder output must fit in its private pipe")
            self.reader = self.public.reader
            self.cancel_read, self.cancel_write = self.pipe()
            if os.fpathconf(self.public.writer.fileno(), "PC_PIPE_BUF") < LIMIT:
                raise ValueError("dispatcher pipe cannot stage one bounded answer")
            if self.read_after_close:
                self.receipt_timer = self.resources.enter_context(PublicDeadline(math.ceil(self.receipt_deadline * 10**9)))
                self.resources.enter_context(self.receipt.stage_timer(self.receipt_timer, self.target))
                self.receipt_poller = select.poll()
                self.receipt_poller.register(self.receipt_timer.fd, select.POLLIN)
                self.receipt_poller.register(self.cancel_read, select.POLLIN)
                self.events.update(receipt_timer_fd=self.receipt_timer.fd, receipt_cancel_fd=self.cancel_read.fileno(),
                                   receipt_wait_deadline_ns=self.receipt_timer.target)
                self.events.update(combined_timer_floor_ns=self.target, publication_timer_fd=self.receipt_timer.fd,
                                   retirement_timer_fd=self.public.timer.fd, retirement_tid=self.public.thread.native_id, retirement_guard_fd=self.public.guard_fd)
            self.thread = threading.Thread(target=self.publish)
            self.thread.start()
            return self
        except BaseException:
            self.resources.close()
            raise

    def wait_for_receipt(self):
        if self.read_after_close:
            fd = self.receipt_timer.fd
            ready = dict(self.receipt_poller.poll())
            if self.cancel_read.fileno() in ready or self.cancel.is_set():
                return None
            if ready != {fd: select.POLLIN}:
                raise ValueError("unexpected receipt visibility timer readiness")
            message, checked = self.receipt.sample_visible()
            if checked >= self.receipt_timer.target or message is None:
                raise TimeoutError("qualified receipt missing before the capture deadline")
            if checked < self.target:
                raise ValueError("combined publication timer woke before its public target")
            self.events["gate_ns"] = checked
            return self.checked_receipt(message, checked)
        while not self.cancel.is_set():
            # message becomes visible only after authenticated installation and
            # its original receipt-relative gate. The stage reads that same object.
            message = self.receipt.message
            remaining = self.receipt_deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("qualified receipt missing before the capture deadline")
            if message is not None:
                return self.checked_receipt(message)
            self.cancel.wait(min(remaining, RECEIPT_POLL_NS / 10**9))
        return None

    def checked_receipt(self, message, checked=None):
        bit, observed = message
        if not readiness_byte(bit):
            raise ValueError("invalid staged receipt")
        self.events["receipt_observed_ns"] = observed
        self.events["receipt_checked_ns"] = time.monotonic_ns() if checked is None else checked
        return bit

    def wait_for_closed_source(self):
        # Both enrolled producers finish within LIMIT bytes. Waiting only for
        # HUP accumulates their fragmented writes inside the private pipe.
        poller = select.poll()
        source = self.raw_source.fileno()
        poller.register(source, 0)
        poller.register(self.cancel_read, select.POLLIN)
        remaining_ms = math.ceil((self.receipt_deadline - time.monotonic()) * 1000)
        ready = dict(poller.poll(max(0, remaining_ms)))
        if self.cancel_read.fileno() in ready:
            return None
        if not ready:
            raise TimeoutError("private decoder pipe still open at capture deadline")
        if ready.get(source) != select.POLLHUP:
            raise ValueError("unexpected decoder pipe closure")
        self.events.update(closed_source_tid=threading.get_native_id(),closed_source_fd=source)
        return True

    def closed_source_size(self, storage):
        if not self.wait_for_closed_source():
            return None
        probe = bytearray(1)
        used = self.raw_source.readinto(storage)
        eof = self.raw_source.readinto(probe)
        if used is None or eof != 0 or used > LIMIT:
            raise ValueError("incomplete or oversized closed decoder pipe")
        return used

    def streaming_source_size(self, storage):
        poller = select.poll()
        poller.register(self.source, select.POLLIN)
        poller.register(self.cancel_read, select.POLLIN)
        used = 0
        while True:
            ready = dict(poller.poll())
            if self.cancel_read.fileno() in ready:
                return None
            mask = ready.get(self.source.fileno(), 0)
            if not mask or mask & ~(select.POLLIN | select.POLLHUP):
                raise ValueError("unexpected staged output readiness")
            count = self.raw_source.readinto(storage[used:])
            if count is None:
                raise BlockingIOError(errno.EAGAIN, os.strerror(errno.EAGAIN))
            if count == 0:
                return used
            used += count
            if used > LIMIT:
                raise ValueError("staged answer exceeds decoder capacity")

    def publish(self):
        try:
            if self.native_stage is not None:
                if not self.wait_for_closed_source():
                    return
                self.native_stage.read(self.raw_source.fileno())
            else:
                storage = memoryview(bytearray(LIMIT + 1))
                used = self.closed_source_size(storage) if self.read_after_close else self.streaming_source_size(storage)
                if used is None:
                    return
                data = storage[:used]
                self.events["bytes"] = used
            self.events["buffered_ns"] = time.monotonic_ns()
            if not self.read_after_close:
                while True:
                    remaining = self.target - time.monotonic_ns()
                    if remaining <= 0:
                        break
                    if self.cancel.wait(remaining / 1e9):
                        return
                self.events["gate_ns"] = time.monotonic_ns()
            if self.receipt is not None:
                bit = self.wait_for_receipt()
                if bit is None:
                    return
                forbidden = (self.native_stage.forbidden(bit) if self.native_stage is not None
                             else (used != 0) & (bit != b"\x01"))
                if forbidden:
                    raise ValueError("positive staged bytes require a positive receipt")
            if self.sender_observer is not None:
                if not self.sender_observer.confirm_sender(bit, self.receipt_deadline, self.cancel):
                    return
                self.events["sender_confirmed_ns"] = time.monotonic_ns()
            self.events["begin_ns"] = time.monotonic_ns()
            if self.native_stage is not None:
                if self.completion_only:
                    self.native_stage.publish_complete(self.public.writer.fileno())
                    self.events["native_write_completed"] = True
                else:
                    self.events["bytes"] = self.native_stage.publish(self.public.writer.fileno())
            elif self.public.writer.write(data) != used:
                raise ValueError("short staged publication")
            self.events["end_ns"] = time.monotonic_ns()
        except Exception as error:
            self.error = error
        finally:
            self.events["writer_close_begin_ns"] = time.monotonic_ns()
            try:
                self.public.writer.close()
                self.events["writer_close_end_ns"] = time.monotonic_ns()
            except Exception as error:
                if self.error is None:
                    self.error = error

    def finish(self):
        self.thread.join()
        if self.error is not None:
            raise self.error
        if "end_ns" not in self.events:
            raise RuntimeError("staged publication was cancelled")
        return self.public.finish(), dict(self.events)

    def __exit__(self, *args):
        self.cancel.set()
        if self.sender_observer is not None:
            self.sender_observer.sender_ready.set()
        self.cancel_write.close()
        self.thread.join()
        self.resources.close()


@contextmanager
def stage_after_spawn(child, cutoff, source, **options):
    # The sender already has its own fd table. If stage acquisition fails,
    # terminate it before Popen.__exit__ waits for a child blocked on input.
    try:
        with StagedDispatch(cutoff, source, **options) as stage:
            yield stage
    except BaseException:
        if child.poll() is None:
            child.kill()
        raise


def check_closed_source_trace(capture, supervisor_pid, events):
    tid, fd = events["closed_source_tid"], events["closed_source_fd"]
    parent = (capture/f"checkpoint.timer.{supervisor_pid}").read_text().splitlines()
    if not any("CLONE_THREAD" in row and re.fullmatch(rf"clone(?:3)?\(.*\)\s+= {tid}", row) for row in parent):
        raise ValueError("closed source reader is not an enrolled supervisor thread")
    rows = [row for row in (capture/f"checkpoint.timer.{tid}").read_text().splitlines()
            if not row.startswith("--- ")]
    reads = [i for i,line in enumerate(rows) if line.startswith(("read(", "readv("))]
    if len(reads) != 2:
        raise ValueError("unexpected closed pipe read count")
    first, second = reads
    n = events["bytes"]
    returned = hex(n) if n else "0"
    data_read = re.fullmatch(rf"read\({fd:#x}, (0x[0-9a-f]+), 0x401\)\s+= {returned}", rows[first])
    eof_read = re.fullmatch(rf"read\({fd:#x}, (0x[0-9a-f]+), 0x1\)\s+= 0", rows[second])
    if (first == 0 or not re.fullmatch(rf"poll\(\[\{{fd={fd}, events=0\}}, \{{fd=\d+, events=POLLIN\}}\], 2, \d+\)\s+= 1 \(\[\{{fd={fd}, revents=POLLHUP\}}\]\)", rows[first-1])
            or data_read is None or eof_read is None):
        raise ValueError("missing decoder pipe closure, fixed data read or EOF probe")
    data_addr = int(data_read[1], 16)
    probe_addr = int(eof_read[1], 16)
    if not data_addr or not probe_addr or data_addr <= probe_addr < data_addr + LIMIT + 1:
        raise ValueError("closed decoder pipe lacks independent data and EOF buffers")
    if "native_stage_sha256" in events and probe_addr != data_addr + LIMIT + 1:
        raise ValueError("different native stage probe address")
    writes = [i for i,row in enumerate(rows) if row.startswith(("write(", "writev("))]
    if len(writes) != 1 or writes[0] <= second:
        raise ValueError("expected one staged write after the EOF probe")
    idx = writes[0]
    call = re.fullmatch(rf"write\((0x[0-9a-f]+), (0x[0-9a-f]+), {returned}\)\s+= {returned}", rows[idx])
    if call is None:
        raise ValueError("different staged write width or return")
    if int(call[2],16) != data_addr:
        raise ValueError("staged write did not use the decoded data buffer")
    output_fd = int(call[1],16)
    if (output_fd <= 2 or output_fd == fd or idx + 1 >= len(rows)
            or not re.fullmatch(rf"close\({output_fd}\)\s+= 0", rows[idx+1])):
        raise ValueError("staged writer did not close the output descriptor")



def check(events, cutoff, reads, earliest_source_ns=0, retirement=None, checkpoint=None, require_sender=False):
    keys = {"target_ns", "gate_ns", "begin_ns", "end_ns", "bytes"}
    close_keys = {"writer_close_begin_ns", "writer_close_end_ns"}
    if not isinstance(events, dict):
        raise ValueError("invalid staged dispatcher publication")
    closed_keys = {"closed_source_tid", "closed_source_fd"}
    if closed_keys.intersection(events):
        if (not closed_keys <= events.keys() or events.get("receipt_gate") != RECEIPT_GATE
                or any(type(events[k]) is not int or events[k] <= 0 for k in closed_keys)):
            raise ValueError("invalid closed source trace identity")
        keys.update(closed_keys)
    if "native_stage_sha256" in events:
        from native_closed_stage import PIN
        if not closed_keys <= keys or events["native_stage_sha256"] != PIN:
            raise ValueError("invalid native closed stage")
        keys.add("native_stage_sha256")
    timer_keys = {"publication_timer_fd", "retirement_timer_fd", "retirement_tid", "retirement_guard_fd"}
    if timer_keys.intersection(events):
        if (not timer_keys | closed_keys <= events.keys() or any(type(events[k]) is not int or events[k] <= 2 for k in timer_keys - {"retirement_tid"})
                or type(events["retirement_tid"]) is not int or events["retirement_tid"] <= 0):
            raise ValueError("incomplete prearmed deadline evidence")
        keys.update(timer_keys)
    receipt_timer_keys = {"receipt_timer_fd", "receipt_cancel_fd", "receipt_wait_deadline_ns"}
    if receipt_timer_keys.intersection(events):
        if (not receipt_timer_keys | timer_keys <= events.keys()
                or any(type(events[k]) is not int or events[k] <= 2 for k in receipt_timer_keys)
                or type(events.get("receipt_checked_ns")) is not int
                or not events["receipt_checked_ns"] < events["receipt_wait_deadline_ns"]):
            raise ValueError("incomplete receipt timer evidence")
        keys.update(receipt_timer_keys)
    if "combined_timer_floor_ns" in events:
        if (not receipt_timer_keys <= keys or events["combined_timer_floor_ns"] != events["target_ns"]
                or events["publication_timer_fd"] != events["receipt_timer_fd"]
                or events.get("gate_ns") != events.get("receipt_checked_ns")):
            raise ValueError("different combined publication timer")
        keys.add("combined_timer_floor_ns")
    if "receipt_gate" in events:
        if (events["receipt_gate"] not in (LEGACY_RECEIPT_GATE, RECEIPT_GATE) or not isinstance(checkpoint, dict)
                or checkpoint.get("joined_handoff") != "direct-slot-v1"
                or checkpoint.get("deadline_ns") != cutoff
                or checkpoint.get("publication_delay_ns") != PUBLICATION_DELAY_NS):
            raise ValueError("staged writer lacks the enrolled receipt gate")
        keys.update(("receipt_gate", "receipt_observed_ns", "receipt_checked_ns"))
        observed, checked = events.get("receipt_observed_ns"), events.get("receipt_checked_ns")
        if (type(checkpoint.get("bit")) is not int or checkpoint["bit"] not in (0,1)
                or (events.get("bytes") and checkpoint["bit"] != 1)
                or type(observed) is not int or type(checked) is not int
                or observed != checkpoint.get("observed_ns") or checked < observed + PUBLICATION_DELAY_NS
                or type(events.get("gate_ns")) is not int or type(events.get("begin_ns")) is not int
                or not events["gate_ns"] <= checked <= events["begin_ns"]
                or not {"buffered_ns", *close_keys} <= events.keys()):
            raise ValueError("staged write lacks its qualified visible receipt")
    if require_sender:
        stamp = events.get("sender_confirmed_ns")
        if (type(stamp) is not int or "receipt_checked_ns" not in keys
                or not events["receipt_checked_ns"] <= stamp <= events["begin_ns"]):
            raise ValueError("missing successful sender confirmation before publication")
        keys.add("sender_confirmed_ns")
    if ((set(events) - {"buffered_ns"}) not in (keys, keys | close_keys)
            or any(type(value) is not int for name, value in events.items() if name not in ("receipt_gate", "native_stage_sha256"))
            or not cutoff + PUBLICATION_AFTER_CUTOFF_NS == events["target_ns"]
            <= events["gate_ns"] <= events["begin_ns"] <= events["end_ns"]
            or ("buffered_ns" in events and not earliest_source_ns <= events["buffered_ns"] <= events["gate_ns"])
            or events["bytes"] != (reads["cumulative_bytes"][-1] if reads["cumulative_bytes"] else 0)
            or not 0 <= events["bytes"] <= LIMIT):
        raise ValueError("invalid staged dispatcher publication")
    # An ordinary successful read from this sole-reader, single-buffer
    # Linux pipe takes the smaller of its demand and the unread suffix.
    pos = 0
    expected = []
    while pos < events["bytes"]:
        pos += min(demand(len(expected)), events["bytes"] - pos)
        expected.append(pos)
    if reads["cumulative_bytes"] != expected:
        raise ValueError("successful staged pipe reads differ from the bounded read schedule")
    # A successful bounded write has one kernel publication cut. Every
    # nonempty queue sample sees the entire as-yet unread suffix.
    begin, end = events["begin_ns"], events["end_ns"]
    for upper in reads["byte_publication_upper_ns"]:
        end = min(end, upper)
    for lower in reads.get("byte_publication_lower_ns", []):
        if lower is not None:
            begin = max(begin, lower)
    for pos, queued in zip([0, *reads["cumulative_bytes"]], reads.get("queued_before_wait", [])):
        if queued and queued != events["bytes"] - pos:
            raise ValueError("partial staged publication in pipe count")
    if begin > end or reads["final_writer_close_upper_ns"] < events["end_ns"]:
        raise ValueError("pipe evidence excludes staged publication")
    result = dict(events, publication_bracket_ns=[begin, end] if events["bytes"] else None)
    if "combined_timer_floor_ns" in events:
        target = events["target_ns"]
        eligible = max(target,events["buffered_ns"],events["receipt_observed_ns"]+PUBLICATION_DELAY_NS)
        result["publication_timing"] = dict(
            prerequisites_after_target_ns=eligible-target,
            check_after_prerequisites_ns=events["receipt_checked_ns"]-eligible,
            write_start_after_check_ns=events["begin_ns"]-events["receipt_checked_ns"],
            write_call_ns=events["end_ns"]-events["begin_ns"])
    if close_keys <= events.keys():
        start, finish = events["writer_close_begin_ns"], events["writer_close_end_ns"]
        if not events["end_ns"] <= start <= finish:
            raise ValueError("invalid staged writer close bracket")
        if retirement is not None:
            # Each descriptor's release is inside its own call. The pipe
            # reaches final hangup when the later release takes effect.
            lower = max(start, retirement["begin_ns"], reads.get("last_open_lower_ns") or 0)
            upper = min(max(finish, retirement["end_ns"]), reads["final_writer_close_upper_ns"])
            if lower > upper:
                raise ValueError("read observations exclude both writer close brackets")
            result["final_writer_close_bracket_ns"] = [lower, upper]
    return result
