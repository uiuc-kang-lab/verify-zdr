import json
from pathlib import Path
import tarfile
import unittest

from sidecar_writer_cost import check


class SidecarCostTest(unittest.TestCase):
    def test_reported_pid_in_both_signed_archives(self):
        root = Path(__file__).parent / "common-sidecar-report-fixture"
        for case in ("admitted", "refused"):
            folder = root / case
            report = json.loads((folder / "completion.json").read_bytes())
            with tarfile.open(folder / "cover.tar.gz") as archive:
                rows = archive.extractfile(f"cover/checkpoint.timer.{report['decoder_pid']}").read().decode().splitlines()
            out = check(rows, report["output_bytes"], report["exit_code"])
            self.assertEqual(out, json.loads((folder / "writer-cost.json").read_bytes()))
            self.assertEqual(out["decoder_return_through_exit"], 21)
            self.assertEqual(out["decoder_entry_through_exit"], 46_107_087)

    def test_short_interrupted_and_malformed_cursors(self):
        begin = "read(0, 0xff00, 0x2000) = 0x10"
        short = "write(0x1, 0x1230, 0x3) = 0x2"
        again = "write(0x1, 0x1232, 0x1) = -1 EINTR (Interrupted system call)"
        full = "write(0x1, 0x1232, 0x1) = 0x1"
        end = "exit_group(0) = ?"
        out = check([begin, short, again, full, end], 3, 0)
        self.assertEqual((out["short_writes"], out["interrupted"], out["decoder_return_through_exit"]), (1, 1, 42))
        for wrong in ([again, full], [short, full.replace("0x1232", "0x1230")], [short, full, full],
                      [short, again], [short, full.replace("0x1)", "0x2)")], [short.replace("= 0x2", "= 0")],
                      [short.replace("= 0x2", "= 0x4")]):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                check([begin, *wrong, end], 3, 0)
        with self.assertRaises(ValueError):
            check([begin, short, full, end], 3, 65)
