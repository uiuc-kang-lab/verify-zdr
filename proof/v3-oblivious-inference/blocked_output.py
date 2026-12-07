"""Public-fixture observer for socket EOF while the client's stdout is full."""
import fcntl
import json
from pathlib import Path
import sys
import math
import os
import select
import secrets
import struct
import subprocess
import termios
import time
from threading import Thread

import public_ticks


class FullPipe:
    def __init__(self, hold_writer=False):
        self.hold_writer = hold_writer
        self.worker = None

    def __enter__(self):
        reader, writer = os.pipe()
        self.reader = os.fdopen(reader, "rb", buffering=0)
        self.writer = os.fdopen(writer, "wb", buffering=0)
        self.capacity = fcntl.fcntl(writer, fcntl.F_GETPIPE_SZ)
        if self.writer.write(bytes(self.capacity)) != self.capacity:
            raise ValueError("could not fill the private output pipe")
        return self

    def collect(self, child, peer, deadline, report):
        if not self.hold_writer:
            self.writer.close()
        peer.settimeout(max(0, deadline - time.monotonic()))
        if peer.recv(1) or child.poll() is not None:
            raise ValueError("expected socket EOF with an unfinished client")
        if self.hold_writer:
            clock = peer.log.elapsed_ns
            gate = {"armed_ns": clock()}
            gate["target_ns"] = gate["armed_ns"] + 1_000_000_000
            def release():
                time.sleep(max(0, gate["target_ns"] - clock()) / 1_000_000_000)
                gate["close_start_ns"] = clock()
                self.writer.close()
                gate["close_return_ns"] = clock()
            self.worker = Thread(target=release)
            self.worker.start()
            report["output_writer_gate"] = gate
        pending, = struct.unpack("i", fcntl.ioctl(self.reader, termios.FIONREAD, struct.pack("i", 0)))
        if pending != self.capacity:
            raise ValueError("stdout pipe was not full at socket EOF")
        report["stdout_drain_started_ns"] = peer.log.elapsed_ns()
        if self.reader.read(self.capacity) != bytes(self.capacity):
            raise ValueError("unexpected pipe contents before release")
        ready, _, _ = select.select([self.reader], [], [], max(0, deadline - time.monotonic()))
        if not ready:
            raise TimeoutError("private output did not become readable")
        readable = peer.log.elapsed_ns()
        available, = struct.unpack("i", fcntl.ioctl(self.reader, termios.FIONREAD, struct.pack("i", 0)))
        # No reader has consumed an answer byte yet. Readability can also
        # mean EOF, so only a positive byte count establishes availability.
        report["private_pipe"] = dict(bytes_before_drain=pending, readable_return_ns=readable,
                                      bytes_at_readable_probe=available,
                                      byte_count_return_ns=peer.log.elapsed_ns(),
                                      atomic_write_limit=os.fpathconf(self.reader.fileno(), "PC_PIPE_BUF"))
        # No requested events: Linux still reports HUP when the last
        # writer closes, even with the entire answer buffered.
        poller = select.poll()
        fd = self.reader.fileno()
        poller.register(fd, 0)
        if self.hold_writer:
            child.wait(timeout=max(0, deadline - time.monotonic()))
            gate["child_wait_return_ns"] = clock()
        start = peer.log.elapsed_ns()
        initial = poller.poll(0)
        first_return = peer.log.elapsed_ns()
        if initial not in ([], [(fd, select.POLLHUP)]):
            raise ValueError("unexpected private writer status")
        if not initial:
            timeout_ms = math.ceil(max(0, deadline - time.monotonic()) * 1000)
            if poller.poll(timeout_ms) != [(fd, select.POLLHUP)]:
                raise TimeoutError("last output writer did not close")
        end = peer.log.elapsed_ns()
        count, = struct.unpack("i", fcntl.ioctl(fd, termios.FIONREAD, struct.pack("i", 0)))
        report["private_pipe"]["last_writer"] = dict(
            first_poll_start_ns=start, first_poll_return_ns=first_return,
            first_poll_hup=bool(initial), hup_observed_ns=end, buffered_at_hup=count)
        _, errors = child.communicate(timeout=max(0, deadline - time.monotonic()))
        report["stdout_capacity_at_socket_eof"] = self.capacity
        report["socket_eof_before_stdout_drain"] = True
        return self.reader.read(), errors

    def __exit__(self, *_):
        if self.worker is not None:
            self.worker.join()
        self.writer.close()
        self.reader.close()


def collect_before_eof(child, peer, deadline, report):
    """Leave stdout unfilled and finish one private read before requesting EOF."""
    ready, _, _ = select.select([child.stdout], [], [], max(0, deadline - time.monotonic()))
    if not ready:
        raise TimeoutError("client output did not become readable")
    start = peer.log.elapsed_ns()
    data = os.read(child.stdout.fileno(), 256)
    end = peer.log.elapsed_ns()
    if not data:
        raise ValueError("private read returned EOF before the answer")
    peer.settimeout(max(0, deadline - time.monotonic()))
    if peer.recv(1):
        raise ValueError("expected orderly client socket EOF")
    rest, errors = child.communicate(timeout=max(0, deadline - time.monotonic()))
    report["private_read_before_eof"] = dict(start_ns=start, end_ns=end, demand=256,
                                             returned_hex=data.hex())
    return data + rest, errors


class StagedOutput:
    """Keep authenticated client stdout private until the recipient release."""

    def __init__(self, jitter=False, public_eof=False, deadline=None, consume=False, probe_wakes=False, probe_clock=False):
        self.probe_clock = probe_clock
        self.clock_reader = None
        self.probe_wakes = probe_wakes
        self.consume = consume
        self.jitter = jitter
        self.public_eof = public_eof
        self.deadline = deadline
        self.armed = False
        self.failure_worker = None

    def pre_eof_failure(self):
        if self.armed or self.deadline is None or self.writer.closed or self.failure_worker is not None:
            return

        def release():
            time.sleep(max(0, self.deadline - time.monotonic()))
            self.writer.close()

        worker = Thread(target=release)
        try:
            worker.start()
        except RuntimeError:
            # A resource-limited launcher can still honor the deadline inline.
            release()
        else:
            self.failure_worker = worker

    def __enter__(self):
        reader, writer = os.pipe()
        self.reader = os.fdopen(reader, "rb", buffering=0)
        self.writer = os.fdopen(writer, "wb", buffering=0)
        return self

    def collect(self, child, peer, deadline, report):
        peer.settimeout(max(0, deadline - time.monotonic()))
        if peer.recv(1):
            raise ValueError("expected socket EOF before arming recipient release")
        clock = peer.log.elapsed_ns
        if self.public_eof:
            row = peer.log.rows[-1]
            if row[:4] != ["client_loopback", "recv", 1, 0]:
                raise ValueError("expected public client EOF return")
            armed = row[5]
            report["target_anchor"] = "public_client_eof_return"
        else:
            armed = clock()
        target = armed + 1_000_000_000
        close_target = target + 100_000_000
        if self.jitter:
            if self.public_eof:
                raw = os.urandom(3)
                write_ticket, close_ticket = public_ticks.decode_slots(raw)
                report["release_word_hex"] = raw.hex()
                tick, width = public_ticks.STEP_NS, 1024
            else:
                tick, width = 1, public_ticks.WIDTH_NS
                write_ticket = secrets.randbelow(width)
                close_ticket = secrets.randbelow(width)
            target += write_ticket * tick
            close_target = armed + 1_400_000_000 + close_ticket * tick
            report["target_randomness"] = dict(tick_ns=tick, width=width, write_ticket=write_ticket,
                                               close_ticket=close_ticket)
        self.armed = True
        timeout = None
        try:
            answer, errors = child.communicate(timeout=max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired as exc:
            # The collector is terminal even if the process is still alive.
            # Keep partial child stdout and stderr out of recipient and error outputs.
            timeout = subprocess.TimeoutExpired(exc.cmd, exc.timeout)
            answer, errors = b"", b""
        staged = clock()
        oversized = len(answer) > 256
        publish = timeout is None and child.returncode == 0 and not oversized
        poller = select.poll()
        poller.register(self.reader, select.POLLIN)

        def probe():
            count, = struct.unpack("i", fcntl.ioctl(self.reader, termios.FIONREAD, struct.pack("i", 0)))
            events = poller.poll(0)
            return [count, events[0][1] if events else 0, clock()]

        reads = []
        drained = bytearray()

        def read_probe(demand):
            begin = clock()
            try:
                data = os.read(self.reader.fileno(), demand)
            except BlockingIOError:
                data = None
            returned = clock()
            reads.append([demand, None if data is None else data.hex(), begin, returned])
            if data is not None:
                drained.extend(data)

        before = probe()
        if self.consume:
            os.set_blocking(self.reader.fileno(), False)
            read_probe(1)
        def write_record():
            start = clock()
            if publish and self.writer.write(answer) != len(answer):
                raise ValueError("incomplete bounded answer write")
            end = clock()
            after = probe()
            partial = None
            if self.consume:
                read_probe(2)
                partial = probe()
                read_probe(256)
                read_probe(1)
            return start, end, after, partial

        def close_writer():
            start = clock()
            self.writer.close()
            return start, clock(), probe()

        if self.public_eof and self.jitter:
            report["wake_clock_origin_ns"] = peer.log.origin_ns
            absolute_eof = peer.log.origin_ns + armed
            if self.probe_clock:
                fd = self.reader.fileno()
                command = [sys.executable, "-B", str(Path(__file__).with_name("clock_probes.py")),
                           str(fd), str(absolute_eof)]
                trace_file = os.environ.get("V3_CLOCK_READER_TRACE")
                if trace_file:
                    command = ["/tracer-lib/ld-linux-x86-64.so.2", "--library-path", "/tracer-lib", "/tracer",
                               "-qq", "-o", trace_file, "-e", "trace=clock_nanosleep,ioctl,poll", *command]
                self.clock_reader = subprocess.Popen(command, pass_fds=(fd,), stdout=subprocess.PIPE, text=True)
            observations = []

            def sample(g):
                if g == 512 or (g == 768 and observations[0][2] == 0):
                    value, = struct.unpack("i", fcntl.ioctl(self.reader, termios.FIONREAD, struct.pack("i", 0)))
                    observations.append([g, "count", value])
                elif g == 1538 and observations[0][2] > 0:
                    events = poller.poll(0)
                    observations.append([g, "ready", events[0][1] if events else 0])

            start, end, after, partial = public_ticks.dispatch(
                absolute_eof + public_ticks.WRITE_BASE_NS, write_ticket * tick, write_record,
                (lambda i: sample(i + 1)) if self.probe_wakes else None)
            close_start, closed, final = public_ticks.dispatch(
                absolute_eof + public_ticks.CLOSE_BASE_NS, close_ticket * tick, close_writer,
                (lambda i: sample(i + 1026)) if self.probe_wakes else None)
            if self.clock_reader is not None:
                encoded, _ = self.clock_reader.communicate(timeout=max(0, deadline-time.monotonic()))
                if self.clock_reader.returncode:
                    raise RuntimeError("clock-driven recipient failed")
                report["clock_probes"] = json.loads(encoded)
            if self.probe_wakes:
                report["wake_probes"] = observations
            report["public_wake_step_ns"] = public_ticks.STEP_NS
        else:
            time.sleep(max(0, target - clock()) / 1_000_000_000)
            start, end, after, partial = write_record()
            time.sleep(max(0, close_target - clock()) / 1_000_000_000)
            close_start, closed, final = close_writer()
        report["staged_output"] = dict(armed_ns=armed, target_ns=target, close_target_ns=close_target,
            staged_ns=staged, before=before, write_attempted=publish, write_ns=[start,end], after=after,
            close_ns=[close_start,closed], final=final, pipe_buf=os.fpathconf(self.reader.fileno(),"PC_PIPE_BUF"))
        if self.consume:
            read_probe(1)
            report["recipient_reads"] = dict(calls=reads, partial=partial)
        if timeout is not None:
            report["staged_output"]["collection_timed_out"] = True
            raise timeout
        if oversized:
            raise ValueError("client output exceeded its verified bound")
        return bytes(drained) + self.reader.read(), errors

    def __exit__(self, exc_type, *_):
        if self.clock_reader is not None and self.clock_reader.poll() is None:
            self.clock_reader.kill()
            self.clock_reader.communicate()
        if exc_type is not None:
            self.pre_eof_failure()
        if self.failure_worker is not None:
            self.failure_worker.join()
        self.writer.close()
        self.reader.close()
