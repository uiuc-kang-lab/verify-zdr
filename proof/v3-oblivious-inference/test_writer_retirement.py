import os
import select
import time
import unittest

from writer_retirement import AFTER_CUTOFF_NS, WriterRetirement, check


class WriterRetirementTest(unittest.TestCase):
    def test_public_duplicate_outlives_producer(self):
        # A distant public opportunity lets the test cancel deterministically.
        with WriterRetirement(time.monotonic_ns() + 10**10) as pipe:
            poll = select.poll()
            poll.register(pipe.reader, select.POLLIN)
            pipe.writer.write(b"x")
            pipe.writer.close()
            self.assertEqual(poll.poll(0)[0][1], select.POLLIN)
            self.assertEqual(pipe.reader.read(1), b"x")
            self.assertEqual(poll.poll(0), [])

    def test_producer_outlives_public_duplicate(self):
        cutoff = time.monotonic_ns() - AFTER_CUTOFF_NS
        with WriterRetirement(cutoff) as pipe:
            evidence = pipe.finish()
            poll = select.poll()
            poll.register(pipe.reader, select.POLLIN)
            self.assertEqual(poll.poll(0), [])
            pipe.writer.close()
            self.assertEqual(poll.poll(0)[0][1], select.POLLHUP)
            reads = dict(select_start_ns=[time.monotonic_ns()],final_writer_close_upper_ns=time.monotonic_ns())
            self.assertEqual(check(evidence,cutoff,reads),evidence)
            reads["final_writer_close_upper_ns"] = evidence["begin_ns"] - 1
            with self.assertRaises(ValueError):
                check(evidence,cutoff,reads)

    def test_enrolled_guard_survives_exception_until_public_deadline(self):
        target = time.monotonic_ns() + 100_000_000
        with self.assertRaisesRegex(RuntimeError, "abort"):
            with WriterRetirement(target-AFTER_CUTOFF_NS, absolute_wait=True,
                                  retain_until_deadline=True) as pipe:
                pipe.writer.close()
                with os.fdopen(os.dup(pipe.reader.fileno()), "rb", buffering=0) as reader:
                    poller = select.poll()
                    poller.register(reader, select.POLLIN)
                    self.assertEqual(poller.poll(0), [])
                raise RuntimeError("abort")
        self.assertLessEqual(target, pipe.events["begin_ns"])
        self.assertLessEqual(pipe.events["end_ns"], time.monotonic_ns())

    def test_existing_stream_remains_owned_by_decoder(self):
        rd, wr = os.pipe()
        with os.fdopen(rd,"rb") as reader, os.fdopen(wr,"wb",buffering=0) as writer:
            with WriterRetirement(time.monotonic_ns()-AFTER_CUTOFF_NS,writer) as pipe:
                pipe.finish()
            writer.write(b"x")
            self.assertEqual(reader.read(1),b"x")
