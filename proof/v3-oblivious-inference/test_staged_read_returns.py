"""Successful ordinary reads on the enrolled single-write Linux pipe."""
from pathlib import Path
import json
import subprocess
import sys
import time
import unittest

import dispatcher_reads
import staged_dispatch


def expected_returns(length):
    # The collector asks for 1, 3, then 1024; the final zero is the EOF read.
    first = min(length, 1)
    second = min(length - first, 3)
    third = length - first - second
    return [n for n in (first, second, third) if n] + [0]


class StagedReadReturnsTest(unittest.TestCase):
    def test_all_bounded_lengths_on_real_stage_and_collector(self):
        for length in range(staged_dispatch.LIMIT + 1):
            with self.subTest(length=length), staged_dispatch.StagedDispatch(0) as stage:
                data = b"x" * length
                stage.writer.write(data)
                stage.writer.close()
                report = {}
                answer = dispatcher_reads.collect_stream(stage.reader, time.monotonic()+5, report, True)
                retirement, publication = stage.finish()
                rows = report["private_output_reads"]
                self.assertEqual([len(bytes.fromhex(row["data"])) for row in rows], expected_returns(length))
                self.assertEqual(answer, data)
                reads = dispatcher_reads.check(rows, answer, 0, 0)
                staged_dispatch.check(publication, 0, reads, retirement=retirement)

    def test_generic_short_return_conflicts_with_enrolled_atomic_publication(self):
        timestamp = staged_dispatch.PUBLICATION_AFTER_CUTOFF_NS
        rows = []
        for i, part in enumerate((b"a", b"b", b"cdefgh", b"")):
            rows.append(dict(demand=dispatcher_reads.demand(i),data=part.hex(),
                             start_ns=timestamp+i, end_ns=timestamp+i))
        reads = dispatcher_reads.check(rows,b"abcdefgh",0,0)
        self.assertFalse(reads["filled_positive_reads"])
        publication = dict(target_ns=timestamp,gate_ns=timestamp,begin_ns=timestamp,end_ns=timestamp,bytes=8)
        with self.assertRaises(ValueError):
            staged_dispatch.check(publication,0,reads)

    def test_stage_observes_source_eof_independently_of_failed_source_status(self):
        with subprocess.Popen([sys.executable,"-c","import os; os.write(1,b'ab'); os._exit(1)"],
                              stdout=subprocess.PIPE) as child, staged_dispatch.StagedDispatch(0,child.stdout) as stage:
            report = {}
            self.assertEqual(dispatcher_reads.collect_stream(stage.reader,time.monotonic()+5,report,True),b"ab")
            self.assertEqual(child.wait(5),1)
            _, publication=stage.finish()
            self.assertEqual(publication["bytes"],2)
            self.assertEqual([len(bytes.fromhex(row["data"])) for row in report["private_output_reads"]],[1,1,0])

    def test_successful_archived_stages(self):
        root = Path(__file__).resolve().parent
        # The production-shaped summary and native control record the staged
        # publication in different places. Use only explicitly staged histories.
        checked = set()
        def check_rows(rows, length):
            self.assertEqual([len(bytes.fromhex(row["data"])) for row in rows],expected_returns(length))
        for path in root.glob("*/summary.json"):
            report=json.loads(path.read_bytes())
            if "staged_publication" not in report:
                continue
            outputs=report if "private_output_reads" in report else json.loads(
                (path.parent/"addressed-reference.json").read_bytes())
            check_rows(outputs["private_output_reads"],report["staged_publication"]["bytes"])
            checked.add("summary")
        for path in root.glob("arm64-*-fixture/control.json"):
            control=json.loads(path.read_bytes())
            if control.get("format") != "v3-arm64-direct-checkpoint-control-v1":
                continue
            check_rows(control["addressed"]["private_output_reads"],control["publication"]["bytes"])
            checked.add("native")
        self.assertEqual(checked,{"summary","native"})


if __name__ == "__main__":
    unittest.main()
