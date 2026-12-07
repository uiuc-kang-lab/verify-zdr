"""Check the combined output gate against Linux timerfd, poll, read and write traces."""
import json
import os
import select
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import Mock, patch

from checkpoint_observer import CheckpointObserver, DispatcherObserver, PUBLICATION_DELAY_NS, ReceiptPublication
from check_public_deadlines import check_details, check_receipt_timer
from prearmed_trace import SET
from staged_dispatch import PUBLICATION_AFTER_CUTOFF_NS, StagedDispatch, check, check_closed_source_trace


def capture(path, early):
    ref = DispatcherObserver(path/"ready",1,start_ns=0)
    ref.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
    # Only capture authenticated receipt installation and the subsequent visibility gate.
    ref.thread = threading.Thread(target=CheckpointObserver.receive,args=(ref,))
    try:
        ref.enroll_client(os.getpid())
        ref.thread.start()
        reader = dict(pid=os.getpid(),tid=ref.thread.native_id,fd=ref.socket.fileno())
        with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as sender:
            bit = bytes([int(early)])
            if early:
                sender.sendto(bit,str(ref.path))
                ref.thread.join(2)
                assert ref.message[0] == bit
            target = time.monotonic_ns() + (30_000_000 if early else -1_000_000)
            cutoff = target - PUBLICATION_AFTER_CUTOFF_NS
            with StagedDispatch(cutoff,receipt=ref.public_received,receipt_deadline=time.monotonic()+3,
                                read_after_close=True) as stage:
                if early:
                    stage.writer.write(b"x")
                stage.writer.close()
                if not early:
                    sender.sendto(bit,str(ref.path))
                guard, events = stage.finish()
                assert stage.reader.read() == (b"x" if early else b"")
        ref.thread.join(2)
        assert events["gate_ns"] == events["receipt_checked_ns"] >= max(target,ref.message[1]+PUBLICATION_DELAY_NS)
        (path/"evidence.json").write_text(json.dumps([reader,events,guard]))
    finally:
        ref.__exit__(None,None,None)


class CombinedTimerTest(unittest.TestCase):
    def test_visibility_and_deadline_use_one_post_lock_sample(self):
        for bit in (b"\0", b"\1"):
            receipt = ReceiptPublication(5)
            receipt._install(bit, 100)
            for at, expected in ((104, None), (105, (bit, 100)), (106, (bit, 100))):
                def sample():
                    self.assertFalse(receipt._condition._is_owned())
                    return at
                with patch("checkpoint_observer.time.monotonic_ns", side_effect=sample) as clock:
                    self.assertEqual(receipt.sample_visible(), (expected, at))
                    clock.assert_called_once_with()
        receipt = ReceiptPublication(5)
        # A late installation after the snapshot cannot retroactively qualify it.
        def install_after_snapshot():
            receipt._install(b"\1", 100)
            return 105
        with patch("checkpoint_observer.time.monotonic_ns", side_effect=install_after_snapshot):
            self.assertEqual(receipt.sample_visible(), (None, 105))

    def test_live_gate_reads_clock_once_and_excludes_deadline(self):
        visible = 100 + PUBLICATION_DELAY_NS
        for bit in (b"\0", b"\1"):
            receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
            receipt._install(bit, 100)
            stage = StagedDispatch(visible - PUBLICATION_AFTER_CUTOFF_NS, receipt=receipt,
                                   receipt_deadline=1, read_after_close=True)
            stage.receipt_timer = Mock(fd=7, target=visible + 1)
            stage.receipt_poller = Mock()
            stage.receipt_poller.poll.return_value = [(7, select.POLLIN)]
            stage.cancel_read = Mock()
            stage.cancel_read.fileno.return_value = 8
            for checked in (visible - 1, visible, visible + 1):
                with patch("time.monotonic_ns", return_value=checked) as clock:
                    if checked == visible:
                        self.assertEqual(stage.wait_for_receipt(), bit)
                        self.assertEqual(stage.events["receipt_checked_ns"], checked)
                    else:
                        with self.assertRaises(TimeoutError):
                            stage.wait_for_receipt()
                    clock.assert_called_once_with()

    def test_both_registration_orders_and_timer_floors(self):
        for early in (False,True):
            with self.subTest(early=early), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp)
                subprocess.run(["strace","-ff","-qq","-o",str(path/"checkpoint.timer"),"-e",
                                "trace=read,write,close,pipe2,fcntl,clone,clone3,recvmsg,poll,clock_nanosleep,timerfd_create,timerfd_settime",
                                "-e","raw=read,write",sys.executable,__file__,tmp,str(int(early))],check=True,timeout=10)
                reader, stage, guard = json.loads((path/"evidence.json").read_bytes())
                check_closed_source_trace(path,reader["pid"],stage)
                self.assertTrue(check_details(path,reader["pid"],stage,guard)["duplicated_pipe_guard"])
                check_receipt_timer(path,reader,stage,PUBLICATION_DELAY_NS)
                cutoff = stage["target_ns"] - PUBLICATION_AFTER_CUTOFF_NS
                checkpoint = dict(bit=int(early),deadline_ns=cutoff,joined_handoff="direct-slot-v1",
                                  observed_ns=stage["receipt_observed_ns"],publication_delay_ns=PUBLICATION_DELAY_NS)
                reads = dict(cumulative_bytes=[1] if early else [],byte_publication_upper_ns=[],
                             final_writer_close_upper_ns=max(guard["end_ns"],stage["writer_close_end_ns"]))
                timing = check(stage,cutoff,reads,retirement=guard,checkpoint=checkpoint)["publication_timing"]
                self.assertTrue(all(value>=0 for value in timing.values()))
                self.assertEqual(sum(timing.values()),stage["end_ns"]-stage["target_ns"])
                visible = stage["receipt_observed_ns"]+PUBLICATION_DELAY_NS
                self.assertEqual(early,stage["target_ns"]>visible)
                armer = path/f"checkpoint.timer.{reader['pid' if early else 'tid']}"
                original = armer.read_text()
                arms = [row for row in original.splitlines() if row.startswith(f"timerfd_settime({stage['receipt_timer_fd']},")]
                qualified = arms[-1]
                match = SET.fullmatch(qualified)
                self.assertEqual(int(match[2])*10**9+int(match[3]),max(visible,stage["target_ns"]))
                wrong = min(visible,stage["target_ns"])
                altered = (qualified[:match.start(2)] + str(wrong//10**9) +
                           qualified[match.end(2):match.start(3)] + str(wrong%10**9) + qualified[match.end(3):])
                armer.write_text(original.replace(qualified,altered))
                with self.assertRaises(ValueError):
                    check_receipt_timer(path,reader,stage,PUBLICATION_DELAY_NS)
                armer.write_text(original)
                worker = path/f"checkpoint.timer.{stage['closed_source_tid']}"
                rows = worker.read_text().splitlines(keepends=True)
                index, = [i for i,row in enumerate(rows) if row.startswith(f"poll([{{fd={stage['receipt_timer_fd']},")]
                for replacement in ([],[rows[index]]*2):
                    worker.write_text("".join(rows[:index]+replacement+rows[index+1:]))
                    with self.assertRaises(ValueError):
                        check_receipt_timer(path,reader,stage,PUBLICATION_DELAY_NS)
                worker.write_text("".join(rows))
                with self.assertRaises(ValueError):
                    check_receipt_timer(path,reader,dict(stage,publication_timer_fd=stage["receipt_cancel_fd"]),PUBLICATION_DELAY_NS)


if __name__ == "__main__":
    if len(sys.argv)==3:
        capture(Path(sys.argv[1]),bool(int(sys.argv[2])))
    else:
        unittest.main()
