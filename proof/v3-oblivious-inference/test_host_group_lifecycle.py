"""Linux thread-group exit observations from a locally launched, cooperative child."""
import copy
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest

from host_group_lifecycle import FORMAT, attempts, audit, observe
from host_task_lifecycle import COUNTED, WALL, capture, replay


def real_group_exit(count=False):
    child = ("import os,sys,threading,time\n"
             "threading.Thread(target=lambda:None).start()\n"
             "while not os.path.exists(sys.argv[1]): time.sleep(.001)\n"
             "os._exit(11)")
    groups = []
    with tempfile.TemporaryDirectory() as temp:
        release = Path(temp) / "exit"
        def sample(kind, tid, birth):
            groups.append(observe(kind, tid, birth))
            if kind == "ending" and birth == 2:
                release.touch()
                deadline = time.monotonic() + 5
                while not os.waitid(os.P_PID, groups[0][1],
                                    WALL | os.WSTOPPED | os.WNOWAIT | os.WNOHANG):
                    if time.monotonic() >= deadline:
                        raise AssertionError("leader did not reach exit stop")
                    time.sleep(.001)
        trace, code = capture([sys.executable, "-c", child, str(release)], count,
                              birth_sweeps=count, group_observer=sample)
    assert code == 11
    return dict(format=FORMAT, trace=trace, groups=groups)


class GroupWitness(unittest.TestCase):
    def test_kernel_status_and_attempts(self):
        record = real_group_exit()
        result = audit(record)
        self.assertEqual(result["differences"], [dict(birth=2, leader=1, ending=0,
                             wait=2816, matches_normal_group_exit=True)])
        self.assertIsNone(result["counted_user_instructions"])
        self.assertFalse(result["strict_status_qualified"])
        self.assertEqual(result["root_wait_status"], 2816)
        with self.assertRaisesRegex(ValueError, "unmatched terminal exit"):
            replay(record["trace"])
        self.assertEqual(attempts([record])["failed_strict_lifecycle_qualifications"], 1)
        with self.assertRaisesRegex(ValueError, "duplicate attempt"):
            attempts([record, record])
        with self.assertRaises(ValueError):
            audit(record["trace"])
        for sample in (1, 2):
            bad = copy.deepcopy(record)
            bad["groups"][sample][4] += 1
            with self.assertRaisesRegex(ValueError, "unknown group leader"):
                audit(bad)
        bad = copy.deepcopy(record)
        next(e for e in bad["trace"]["events"] if e[:1] == ["exit"] and e[2] == 2)[3] = 256
        self.assertFalse(audit(bad)["differences"][0]["matches_normal_group_exit"])

    @unittest.skipUnless(os.environ.get("V3_HOST_INSTRUCTION_PMU") == "1", "requires host PMU")
    def test_real_counted_group_exit(self):
        record = real_group_exit(True)
        result = audit(record)
        self.assertGreater(result["counted_user_instructions"], 0)
        self.assertFalse(result["strict_status_qualified"])
        self.assertTrue(result["differences"][0]["matches_normal_group_exit"])
        self.assertEqual(len(record["trace"]["birth_samples"]), 2)

    def test_independent_counter_coverage(self):
        record = real_group_exit()
        trace = record["trace"]
        rows = []
        for e in trace["events"]:
            kind, tid, birth, *_ = e
            if kind == "ending":
                rows.append(["counter_stop", tid, birth, 10*birth, 9, 9])
            rows.append(e)
            if kind in ("root", "clone"):
                rows.append(["counter_start", tid, birth])
        trace.update(format=COUNTED, events=rows)
        self.assertEqual(audit(record)["counted_user_instructions"], 30)
        next(e for e in rows if e[0] == "counter_stop")[-1] = 1
        report = attempts([record])
        self.assertEqual(report["failed_evidence_checks"], 1)
        self.assertEqual(report["failed_strict_lifecycle_qualifications"], 1)
        self.assertNotIn("counted_user_instructions", report["results"][0])


if __name__ == "__main__":
    unittest.main()
