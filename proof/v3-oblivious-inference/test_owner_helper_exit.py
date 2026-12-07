import json
from pathlib import Path
import re
import tarfile
import tempfile
import unittest

from check_owner_helper_exit import check


class OwnerHelperExitTest(unittest.TestCase):
    def archive(self, case):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        root = Path(scratch.name)
        archive = Path(__file__).with_name("framed-recipient-fixture")/case/"cover.tar.gz"
        with tarfile.open(archive) as files:
            files.extractall(root, filter="data")
        return root/"cover"

    def test_both_checked_helpers_exit_before_both_closes(self):
        for case in ("joined-admitted", "joined-refused"):
            with self.subTest(case=case):
                run = self.archive(case)
                result = check(run)
                self.assertNotEqual(result["admission_pid"], result["preparation_pid"])
                self.assertGreater(result["stage_close_minus_last_exit_upper_ns"], 0)
                self.assertGreater(result["guard_close_minus_last_exit_upper_ns"], 0)
                ref = run/"session/addressed-reference.json"
                late = json.loads(ref.read_bytes())
                guard = json.loads((run/"session/summary.json").read_bytes())["writer_retirement"]["begin_ns"]
                late["events"]["prepared_ns"] = guard+7
                ref.write_text(json.dumps(late))
                self.assertEqual(check(run)["guard_close_minus_last_exit_upper_ns"], -7)

    def test_helper_transfers_thread_births_and_termination(self):
        run = self.archive("joined-admitted")
        evidence = check(run)
        prep = run/f'checkpoint.timer.{evidence["preparation_pid"]}'
        original = prep.read_text()
        for old, new in (
            ("F_SETFD, 0", "F_SETFD, 1"),
            ("write(0x1,", "write(0x7,"),
            ("= 0x470e0000", "= 0"),
            ("exit_group(0)", "exit_group(1)"),
            ("write(0x1,", "fork() = 99\nwrite(0x1,"),
        ):
            with self.subTest(new=new):
                self.assertIn(old, original)
                prep.write_text(original.replace(old,new))
                with self.assertRaises(ValueError):
                    check(run)
        prep.write_text(original)
        text = rf'--- SIGCHLD .*si_pid={evidence["preparation_pid"]}, .*si_status=0, .* ---\n'
        signals = [path for path in run.glob("checkpoint.timer.*") if re.search(text,path.read_text())]
        self.assertEqual(len(signals),1)
        signals[0].write_text(re.sub(text, "", signals[0].read_text()))
        with self.assertRaisesRegex(ValueError, "death signal"):
            check(run)
