from contextlib import ExitStack, contextmanager
import fcntl
from itertools import product
import os
import select
import struct
import subprocess
import sys
import termios
import tempfile
from pathlib import Path
import threading
import time
import unittest
from unittest.mock import Mock

from checkpoint_observer import JoinedFrameObserver, PUBLICATION_DELAY_NS, ReceiptPublication
from staged_dispatch import LEGACY_RECEIPT_GATE, LIMIT, PUBLICATION_AFTER_CUTOFF_NS, RECEIPT_GATE, StagedDispatch, check, check_closed_source_trace, stage_after_spawn


@contextmanager
def receipt_gated_stage(role, cutoff, receipt, deadline, **options):
    if role == "genuine":
        with StagedDispatch(cutoff, receipt=receipt, receipt_deadline=deadline, **options) as stage:
            yield stage, stage.writer
    else:
        # The cover decoder supplies its own pipe to the same stage.
        rd, wr = os.pipe()
        with os.fdopen(rd,"rb",buffering=0) as source, os.fdopen(wr,"wb",buffering=0) as writer:
            with StagedDispatch(cutoff, source, receipt=receipt, receipt_deadline=deadline, **options) as stage:
                yield stage, writer


class StagedDispatchTest(unittest.TestCase):
    def test_joined_frame_requires_successful_sender_after_decoder_eof(self):
        for bit, sender_ok, authorized in product((0, 1), repeat=3):
            with self.subTest(bit=bit, sender_ok=sender_ok, authorized=authorized):
                receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
                receipt.publish(bytes([bit]), time.monotonic_ns()-PUBLICATION_DELAY_NS)
                observer = object.__new__(JoinedFrameObserver)
                observer.sender_ready = threading.Event()
                observer.sender_ok = sender_ok
                observer.authorized = authorized
                entered = threading.Event()
                confirm = observer.confirm_sender
                def observed(*args):
                    entered.set()
                    return confirm(*args)
                observer.confirm_sender = observed
                with receipt_gated_stage("genuine", time.monotonic_ns()-2*10**9,
                        receipt, time.monotonic()+5, read_after_close=True,
                        sender_observer=observer) as (stage, writer):
                    data = b"x" if bit else b""
                    writer.write(data)
                    writer.close()
                    self.assertTrue(entered.wait(2))
                    self.assertFalse(select.select([stage.reader], [], [], 0)[0])
                    observer.sender_ready.set()
                    if sender_ok and authorized == bit:
                        _, events = stage.finish()
                        self.assertLessEqual(events["sender_confirmed_ns"], events["begin_ns"])
                        self.assertEqual(stage.reader.read(), data)
                    else:
                        with self.assertRaisesRegex(ValueError, "sender exit"):
                            stage.finish()
                        self.assertNotIn("begin_ns", stage.events)

    def test_cancelled_join_with_unretired_guard_returns_only_eof(self):
        receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
        receipt.publish(b"\x01", time.monotonic_ns()-PUBLICATION_DELAY_NS)
        observer = object.__new__(JoinedFrameObserver)
        observer.sender_ready = threading.Event()
        entered = threading.Event()
        confirm = observer.confirm_sender
        def observed(*args):
            entered.set()
            return confirm(*args)
        observer.confirm_sender = observed
        with ExitStack() as resources:
            # Publication is eligible now and guard retirement is still in the future.
            cutoff = time.monotonic_ns() - PUBLICATION_AFTER_CUTOFF_NS
            with receipt_gated_stage("genuine", cutoff, receipt, time.monotonic()+10,
                    read_after_close=True, sender_observer=observer) as (stage, writer):
                reader = resources.enter_context(os.fdopen(os.dup(stage.reader.fileno()), "rb", buffering=0))
                writer.write(b"x")
                writer.close()
                self.assertTrue(entered.wait(2))
                self.assertFalse(select.select([reader], [], [], 0)[0])
            self.assertNotIn("begin_ns", stage.events)
            self.assertFalse(stage.thread.is_alive())
            self.assertTrue(select.select([reader], [], [], 0)[0])
            self.assertEqual(reader.read(), b"")

    def test_orderly_abort_holds_public_pipe_to_retirement_in_both_roles(self):
        from writer_retirement import AFTER_CUTOFF_NS
        for role in ("genuine", "cover"):
            receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
            target = time.monotonic_ns() + 150_000_000
            with self.subTest(role=role), ExitStack() as resources:
                with self.assertRaisesRegex(RuntimeError, "abort"):
                    with receipt_gated_stage(role, target-AFTER_CUTOFF_NS, receipt,
                            time.monotonic()+5, read_after_close=True, retain_guard=True) as (stage, writer):
                        reader = resources.enter_context(os.fdopen(os.dup(stage.reader.fileno()), "rb", buffering=0))
                        writer.write(b"x")
                        self.assertFalse(select.select([reader], [], [], 0)[0])
                        raise RuntimeError("abort")
                self.assertNotIn("begin_ns", stage.events)
                self.assertGreaterEqual(stage.public.events["begin_ns"], target)
                self.assertEqual(reader.read(), b"")

    def test_postfork_acquisition_failure_reaps_blocked_sender(self):
        receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
        with tempfile.TemporaryFile() as source, subprocess.Popen(
                [sys.executable, "-c", "import sys; sys.stdin.buffer.read()"],
                stdin=subprocess.PIPE) as child:
            with self.assertRaisesRegex(ValueError, "private pipe"):
                with stage_after_spawn(child, time.monotonic_ns(), source, receipt=receipt,
                        receipt_deadline=time.monotonic()+5, read_after_close=True):
                    self.fail("invalid source reached the stage")
            self.assertLess(child.wait(timeout=2), 0)

    def test_closed_source_uses_one_bounded_read_and_one_eof_probe(self):
        for role, size in product(("genuine","cover"),(0,1,LIMIT,LIMIT+1)):
            with self.subTest(role=role,size=size):
                receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
                receipt.publish(bytes([int(size != 0)]),time.monotonic_ns()-PUBLICATION_DELAY_NS)
                with receipt_gated_stage(role,time.monotonic_ns()-2*10**9,receipt,time.monotonic()+5,
                                         read_after_close=True) as (stage, writer):
                    calls = []
                    readinto = stage.raw_source.readinto
                    def record_read(buffer):
                        count = readinto(buffer)
                        calls.append((len(buffer),count))
                        return count
                    stage.raw_source.readinto = record_read
                    data = bytes(i%251 for i in range(size))
                    for start in range(0,size,37):
                        writer.write(data[start:start+37])
                    self.assertEqual(calls,[])
                    writer.close()
                    if size <= LIMIT:
                        _, events = stage.finish()
                        self.assertEqual(events["closed_source_fd"],stage.raw_source.fileno())
                        self.assertEqual(stage.reader.read(),data)
                    else:
                        with self.assertRaisesRegex(ValueError,"oversized"):
                            stage.finish()
                        self.assertNotIn("begin_ns",stage.events)
                    self.assertEqual(calls,[(LIMIT+1,size),(1,0)])

    def test_closed_source_receipt_wait_times_out_or_cancels_before_publication(self):
        for cancel in (True, False):
            receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
            entered = threading.Event()
            with self.subTest(cancel=cancel), receipt_gated_stage(
                    "cover", time.monotonic_ns()-2*10**9, receipt, time.monotonic()+(5 if cancel else 0.15),
                    read_after_close=True) as (stage, writer):
                wait = stage.wait_for_receipt
                def wait_for_receipt():
                    entered.set()
                    return wait()
                stage.wait_for_receipt = wait_for_receipt
                writer.close()
                self.assertTrue(entered.wait(2))
                if not cancel:
                    with self.assertRaisesRegex(TimeoutError,"qualified receipt missing"):
                        stage.finish()
            self.assertNotIn("begin_ns",stage.events)
            # A publisher that outlives teardown cannot rearm a recycled descriptor.
            receipt.publish(b"\0",time.monotonic_ns()-PUBLICATION_DELAY_NS)

    def test_visible_receipt_cannot_release_past_capture_deadline(self):
        receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
        receipt.publish(b"\x01",time.monotonic_ns()-PUBLICATION_DELAY_NS)
        with receipt_gated_stage("genuine",time.monotonic_ns()+10**9,receipt,time.monotonic()+0.10,
                                 read_after_close=True) as (stage,writer):
            writer.write(b"x")
            writer.close()
            with self.assertRaises(TimeoutError):
                stage.finish()
            self.assertNotIn("begin_ns",stage.events)

    def test_prearmed_deadlines_release_at_targets_and_allow_early_teardown(self):
        receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
        receipt.publish(b"\0", time.monotonic_ns()-PUBLICATION_DELAY_NS)
        cutoff = time.monotonic_ns() - PUBLICATION_AFTER_CUTOFF_NS + 30_000_000
        with receipt_gated_stage("genuine", cutoff, receipt, time.monotonic()+5,
                                 read_after_close=True) as (stage, writer):
            writer.close()
            guard, events = stage.finish()
            self.assertGreaterEqual(events["begin_ns"], events["target_ns"])
            self.assertGreaterEqual(guard["begin_ns"], guard["target_ns"])
            self.assertNotEqual(events["publication_timer_fd"], events["retirement_timer_fd"])
            self.assertNotEqual(events["retirement_tid"], events["closed_source_tid"])
        with receipt_gated_stage("cover", time.monotonic_ns()+60*10**9, receipt, time.monotonic()+5,
                                 read_after_close=True) as (waiting, writer):
            writer.close()
        self.assertNotIn("begin_ns", waiting.events)
        self.assertNotIn("begin_ns", waiting.public.events)

    def test_closed_source_replay_binds_both_syscalls_and_hangup(self):
        with tempfile.TemporaryDirectory() as tmp:
            capture = Path(tmp)
            (capture/"checkpoint.timer.9").write_text("clone(flags=CLONE_THREAD) = 13\n")
            worker = capture/"checkpoint.timer.13"
            trace = ("poll([{fd=5, events=0}, {fd=7, events=POLLIN}], 2, 5000) = 1 ([{fd=5, revents=POLLHUP}])\n"
                     "read(0x5, 0x401a, 0x401) = 0x2\nread(0x5, 0x6000, 0x1) = 0\n"
                     "write(0x6, 0x401a, 0x2) = 0x2\nclose(6) = 0\n")
            events = dict(closed_source_tid=13,closed_source_fd=5,bytes=2)
            worker.write_text(trace)
            check_closed_source_trace(capture,9,events)
            for old, new in (("POLLHUP","POLLIN"),("0x401)","0x400)"),("= 0x2","= 0x1"),
                             ("0x6000, 0x1","0x6000, 0x2"),("= 0\n","= 0x1\n"),
                             ("0x401a, 0x2)","0x401a, 0x1)"),("close(6)","close(5)"),
                             ("0x6000","0x441a"), ("write(0x6, 0x401a","write(0x6, 0x401b")):
                with self.subTest(change=new), self.assertRaises(ValueError):
                    worker.write_text(trace.replace(old,new))
                    check_closed_source_trace(capture,9,events)

    def test_closed_source_rejects_a_writer_held_past_deadline(self):
        receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
        with receipt_gated_stage("genuine",time.monotonic_ns(),receipt,time.monotonic()+0.04,
                                 read_after_close=True) as (stage, writer):
            writer.write(b"unfinished")
            with self.assertRaisesRegex(TimeoutError,"still open"):
                stage.finish()
            self.assertNotIn("begin_ns",stage.events)

    def test_completed_source_stays_hidden_before_slot(self):
        with StagedDispatch(time.monotonic_ns()+10**10) as stage:
            waiting = threading.Event()
            wait = stage.cancel.wait
            def wait_after_buffering(timeout):
                waiting.set()
                return wait(timeout)
            stage.cancel.wait = wait_after_buffering
            stage.writer.write(b"answer")
            stage.writer.close()
            self.assertTrue(waiting.wait(2))
            self.assertLess(stage.events["buffered_ns"],stage.target)
            poll = select.poll()
            poll.register(stage.reader,select.POLLIN)
            self.assertEqual(poll.poll(0), [])
            # Producer EOF is still separately observable after the buffer is drained.
            poll.register(stage.source,select.POLLIN)
            self.assertEqual(poll.poll(0), [(stage.source.fileno(), select.POLLHUP)])

    def test_genuine_output_waits_for_positive_visible_receipt(self):
        cutoff = time.monotonic_ns()-10**9
        receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
        reached = threading.Event()
        with StagedDispatch(cutoff,receipt=receipt,receipt_deadline=time.monotonic()+5) as stage:
            wait = stage.wait_for_receipt
            def checkpoint_wait():
                reached.set()
                return wait()
            stage.wait_for_receipt = checkpoint_wait
            stage.writer.write(b"ab")
            stage.writer.close()
            self.assertTrue(reached.wait(2))
            self.assertEqual(select.select([stage.reader],[],[],0)[0],[])
            count, = struct.unpack("i",fcntl.ioctl(stage.reader,termios.FIONREAD,bytes(4)))
            self.assertEqual(count,0)
            observed = time.monotonic_ns()
            receipt.publish(b"\x01",observed)
            _, events = stage.finish()
            self.assertEqual(stage.reader.read(),b"ab")
        self.assertEqual(events["receipt_gate"],RECEIPT_GATE)
        self.assertEqual(events["receipt_observed_ns"],observed)
        self.assertLessEqual(observed+PUBLICATION_DELAY_NS,events["receipt_checked_ns"])
        self.assertLessEqual(events["receipt_checked_ns"],events["begin_ns"])
        end = time.monotonic_ns()
        reads = dict(cumulative_bytes=[1,2],byte_publication_upper_ns=[end,end],final_writer_close_upper_ns=end)
        checkpoint = dict(bit=1,observed_ns=observed,publication_delay_ns=PUBLICATION_DELAY_NS,
                          deadline_ns=cutoff,joined_handoff="direct-slot-v1")
        self.assertEqual(check(events,cutoff,reads,checkpoint=checkpoint)["receipt_gate"],RECEIPT_GATE)
        legacy = dict(events,receipt_gate=LEGACY_RECEIPT_GATE)
        self.assertEqual(check(legacy,cutoff,reads,checkpoint=checkpoint)["receipt_gate"],LEGACY_RECEIPT_GATE)
        for changed in (dict(events,receipt_gate="unknown"),dict(events,receipt_observed_ns=observed-1),dict(events,receipt_checked_ns=observed),
                        dict(events,receipt_checked_ns=events["begin_ns"]+1)):
            with self.assertRaises(ValueError):
                check(changed,cutoff,reads,checkpoint=checkpoint)
        for wrong in (None,dict(checkpoint,bit=0),dict(checkpoint,joined_handoff="unknown")):
            with self.assertRaises(ValueError):
                check(events,cutoff,reads,checkpoint=wrong)

    def test_receipt_gate_handles_empty_zero_timeout_and_cancel(self):
        cases = ("positive", "zero", "timed_out", "cancelled")
        for role, data, case in product(("genuine","cover"), (b"",b"ab"), cases):
            with self.subTest(role=role,case=case,size=len(data)):
                receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
                cutoff = time.monotonic_ns()-10**9
                deadline = time.monotonic()+(-1 if case=="timed_out" else 5)
                with receipt_gated_stage(role,cutoff,receipt,deadline) as (stage, writer):
                    entered=threading.Event()
                    wait=stage.wait_for_receipt
                    def observe_wait():
                        entered.set()
                        return wait()
                    stage.wait_for_receipt=observe_wait
                    if data:
                        writer.write(data)
                    writer.close()
                    self.assertTrue(entered.wait(2))
                    bit = int(case=="positive")
                    accepted = case=="positive" or (case=="zero" and not data)
                    if case in ("positive","zero"):
                        self.assertEqual(select.select([stage.reader],[],[],0)[0],[])
                        observed=time.monotonic_ns()
                        receipt.publish(bytes([bit]),observed)
                    if case=="cancelled":
                        stage.cancel.set()
                        with self.assertRaisesRegex(RuntimeError,"cancelled"):
                            stage.finish()
                    elif accepted:
                        _, events=stage.finish()
                        self.assertEqual(events["receipt_gate"],RECEIPT_GATE)
                        self.assertEqual(events["receipt_observed_ns"],observed)
                        self.assertLessEqual(observed + PUBLICATION_DELAY_NS,events["receipt_checked_ns"])
                        if not data:
                            checkpoint=dict(bit=bit,observed_ns=observed,deadline_ns=cutoff,
                                            publication_delay_ns=PUBLICATION_DELAY_NS,joined_handoff="direct-slot-v1")
                            reads=dict(cumulative_bytes=[],byte_publication_upper_ns=[],
                                       final_writer_close_upper_ns=time.monotonic_ns())
                            check(events,cutoff,reads,checkpoint=checkpoint)
                            missing=events.copy()
                            del missing["receipt_checked_ns"]
                            with self.assertRaises(ValueError):
                                check(missing,cutoff,reads,checkpoint=checkpoint)
                    else:
                        with self.assertRaises(TimeoutError if case=="timed_out" else ValueError):
                            stage.finish()
                    stage.public.finish()
                    self.assertEqual(os.read(stage.reader.fileno(),16), data if accepted else b"")
                    self.assertEqual(os.read(stage.reader.fileno(),16), b"")
                    self.assertIn("writer_close_end_ns",stage.events)
                    if not accepted:
                        self.assertNotIn("begin_ns",stage.events)

    def test_exceptional_close_with_and_without_retired_guard(self):
        for role, retired in product(("genuine", "cover"), (False, True)):
            with self.subTest(role=role, retired=retired), ExitStack() as resources:
                receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
                cutoff = time.monotonic_ns() + (-2 if retired else 60) * 10**9
                with receipt_gated_stage(role, cutoff, receipt, time.monotonic()+5) as (stage, source):
                    # Retain only the recipient end across supervisor teardown.
                    reader = resources.enter_context(os.fdopen(os.dup(stage.reader.fileno()), "rb", buffering=0))
                    os.set_blocking(reader.fileno(), False)
                    poll = select.poll()
                    poll.register(reader, select.POLLIN)
                    if retired:
                        stage.public.finish()
                    source.write(b"x" * (LIMIT+1))
                    source.close()
                    with self.assertRaisesRegex(ValueError, "exceeds decoder capacity"):
                        stage.finish()
                    self.assertIsNone(receipt.message)
                    self.assertEqual(struct.unpack("i", fcntl.ioctl(reader, termios.FIONREAD, bytes(4))), (0,))
                    if retired:
                        self.assertEqual(poll.poll(0), [(reader.fileno(), select.POLLHUP)])
                        self.assertEqual(os.read(reader.fileno(), 1), b"")
                    else:
                        self.assertEqual(poll.poll(0), [])
                        with self.assertRaises(BlockingIOError):
                            os.read(reader.fileno(), 1)
                self.assertEqual(poll.poll(0), [(reader.fileno(), select.POLLHUP)])
                self.assertEqual(os.read(reader.fileno(), 1), b"")

    def test_segmented_late_source_publishes_only_after_close(self):
        with StagedDispatch(time.monotonic_ns()-10**9) as stage:
            stage.writer.write(b"a")
            poll = select.poll()
            poll.register(stage.reader,select.POLLIN)
            self.assertEqual(poll.poll(20), [])
            stage.writer.write(b"b"*(LIMIT-1))
            stage.writer.close()
            _, events = stage.finish()
            self.assertEqual(stage.reader.read(), b"a"+b"b"*(LIMIT-1))
            self.assertEqual(events["bytes"], LIMIT)
            self.assertGreaterEqual(events["begin_ns"], events["target_ns"])

    def test_oversize_fails_without_publishing_a_prefix(self):
        with StagedDispatch(time.monotonic_ns()-10**9) as stage:
            stage.writer.write(b"x"*(LIMIT+1))
            stage.writer.close()
            with self.assertRaisesRegex(ValueError,"exceeds decoder capacity"):
                stage.finish()
            stage.public.finish()
            self.assertEqual(stage.reader.read(), b"")

    def test_gated_writer_calls_once_for_empty_and_nonempty_output(self):
        for bit, data in ((0,b""), (1,b""), (1,b"reply"), (0,b"withheld")):
            receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
            with self.subTest(bit=bit,data=data), receipt_gated_stage(
                    "genuine",time.monotonic_ns()-10**9,receipt,time.monotonic()+5) as (stage, source):
                output = Mock(wraps=stage.public.writer)
                stage.public.writer = output
                source.write(data)
                source.close()
                receipt.publish(bytes([bit]),time.monotonic_ns())
                if bit == 0 and data:
                    with self.assertRaisesRegex(ValueError, "positive receipt"):
                        stage.finish()
                    output.write.assert_not_called()
                else:
                    stage.finish()
                    output.write.assert_called_once_with(memoryview(data))
                    self.assertEqual(stage.reader.read(),data)

    def test_short_recipient_write_keeps_the_observed_prefix_and_fails_capture(self):
        with StagedDispatch(time.monotonic_ns()-10**9) as stage:
            writer = stage.public.writer
            short = Mock(wraps=writer)
            short.write.side_effect = lambda data: writer.write(data[:1])
            stage.public.writer = short
            stage.writer.write(b"ab")
            stage.writer.close()
            with self.assertRaisesRegex(ValueError,"short staged publication"):
                stage.finish()
            stage.public.finish()
            self.assertEqual(stage.reader.read(),b"a")

    def test_empty_result_and_cancellation(self):
        with StagedDispatch(time.monotonic_ns()-10**9) as stage:
            stage.writer.close()
            _, events = stage.finish()
            self.assertEqual(events["bytes"], 0)
            self.assertEqual(stage.reader.read(), b"")
        with StagedDispatch(time.monotonic_ns()-10**9):
            pass  # The producer is still open when context cleanup cancels the poll.

    def test_last_writer_uses_both_closes_and_the_reader_samples(self):
        t = PUBLICATION_AFTER_CUTOFF_NS
        events = dict(target_ns=t, gate_ns=t, begin_ns=t, end_ns=t+1, bytes=0,
                      writer_close_begin_ns=t+3, writer_close_end_ns=t+8)
        reads = dict(cumulative_bytes=[], byte_publication_upper_ns=[],
                     last_open_lower_ns=t+4, final_writer_close_upper_ns=t+12)
        for start, end, expected in ((1, 2, [4, 8]), (11, 15, [11, 12]), (5, 7, [5, 8])):
            guard = dict(begin_ns=t+start, end_ns=t+end)
            self.assertEqual(check(events, 0, reads, retirement=guard)["final_writer_close_bracket_ns"],
                             [t+k for k in expected])
        guard = dict(begin_ns=t+2, end_ns=t+3)
        with self.assertRaises(ValueError):
            check(events, 0, dict(reads, last_open_lower_ns=t+9), retirement=guard)
        with self.assertRaises(ValueError):
            check(dict(events, writer_close_begin_ns=t-2), 0, reads, retirement=guard)
        partial = events.copy()
        del partial["writer_close_end_ns"]
        with self.assertRaises(ValueError):
            check(partial, 0, reads, retirement=guard)

    def test_replay_rejects_partial_count_or_impossible_atomic_bracket(self):
        t = PUBLICATION_AFTER_CUTOFF_NS
        events = dict(target_ns=t,gate_ns=t+1,begin_ns=t+2,end_ns=t+6,bytes=2)
        reads = dict(cumulative_bytes=[1,2], byte_publication_upper_ns=[t+5,t+7],
                     byte_publication_lower_ns=[t+1,t+3], queued_before_wait=[0,1,0], final_writer_close_upper_ns=t+9)
        self.assertEqual(check(events,0,reads)["publication_bracket_ns"],[t+3,t+5])
        self.assertEqual(check(dict(events,buffered_ns=t),0,reads,t)["buffered_ns"],t)
        fragmented = dict(reads, cumulative_bytes=[1,3,8])
        with self.assertRaisesRegex(ValueError, "read schedule"):
            check(dict(events,bytes=8),0,fragmented)
        with self.assertRaises(ValueError):
            check(dict(events,buffered_ns=t-1),0,reads,t)
        with self.assertRaises(ValueError):
            check(dict(events,buffered_ns=t+2),0,reads,t)
        with self.assertRaises(ValueError):
            check(events,0,dict(reads,queued_before_wait=[1,1,0]))
        with self.assertRaises(ValueError):
            check(events,0,dict(reads,byte_publication_upper_ns=[t+1,t+7]))
