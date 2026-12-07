import json
from pathlib import Path
import tarfile
import unittest

from checkpoint_observer import PUBLICATION_DELAY_NS


def publication_summary(fixture, role):
    with tarfile.open(fixture/f"{role}.tar.gz") as archive:
        def read(name):
            return archive.extractfile(f"{role}/{name}").read()
        stage = json.loads(read("session/summary.json"))["staged_publication"]
        fd = stage["receipt_timer_fd"]
        if (fd != stage["publication_timer_fd"] or stage["combined_timer_floor_ns"] != stage["target_ns"]
                or stage["receipt_checked_ns"] != stage["gate_ns"]):
            raise ValueError("different publication and receipt timers or gate")
        rows = read(f"checkpoint.timer.{stage['closed_source_tid']}").decode().splitlines()
        reads = [i for i,row in enumerate(rows) if row.startswith(("read(", "readv("))]
        writes = [i for i,row in enumerate(rows) if row.startswith(("write(", "writev("))]
        waits = [i for i,row in enumerate(rows) if row.startswith(("poll(", "ppoll(", "select(", "pselect6("))]
        final_waits = [i for i in waits if i > reads[-1]]
        if (len(reads)!=2 or len(writes)!=1 or len(final_waits)!=1 or final_waits[0] >= writes[0]
                or not rows[final_waits[0]].startswith(f"poll([{{fd={fd}, events=POLLIN}},")):
            raise ValueError("different timer wait or source/read/write order")
        visible = stage["receipt_observed_ns"] + PUBLICATION_DELAY_NS
        eligible = max(stage["target_ns"], stage["buffered_ns"], visible)
        t = dict(prerequisites_after_target_ns=eligible-stage["target_ns"],
                 check_after_prerequisites_ns=stage["receipt_checked_ns"]-eligible,
                 write_start_after_check_ns=stage["begin_ns"]-stage["receipt_checked_ns"],
                 write_call_ns=stage["end_ns"]-stage["begin_ns"])
        return t, dict(timer_fd=fd, stager_tid=stage["closed_source_tid"], post_source_waits=len(final_waits),
                       buffered_ns=stage["buffered_ns"], public_target_ns=stage["target_ns"],
                       visible_ns=visible, timer_target_ns=max(stage["target_ns"],visible))


class CombinedPublicationTimerFixtureTest(unittest.TestCase):
    def test_one_wait_in_each_role(self):
        fixture = Path(__file__).resolve().parent/"combined-publication-timer-fixture"
        signed = json.loads((fixture/"pair.json").read_bytes())
        report = json.loads((fixture/"combined-timers.json").read_bytes())
        self.assertTrue(signed["same_observed_outcome"])
        self.assertEqual(signed["closed_source_reads"],{"genuine":[3,0],"cover":[3,0]})
        self.assertIn("sidecar_slot_ns",signed)
        self.assertEqual(signed["owner_admission"]["decision_bytes"],1)
        for role in ("genuine","cover"):
            timings, observed = publication_summary(fixture,role)
            self.assertEqual(timings,signed["combined_publication_timer"][role])
            self.assertEqual(observed,report[role])
            self.assertTrue(all(x>=0 for x in timings.values()))
            self.assertTrue(signed["sender_exit_read_set"][role]["readable"])
