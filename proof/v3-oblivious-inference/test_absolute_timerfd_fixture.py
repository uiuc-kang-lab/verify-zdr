import json
from pathlib import Path
import tarfile
import tempfile
import unittest

from check_public_deadlines import check


class AbsoluteTimerfdFixtureTest(unittest.TestCase):
    def test_separate_deadlines_on_both_captured_roles(self):
        fixture = Path(__file__).parent / "absolute-timerfd-admitted-fixture"
        paired = json.loads((fixture / "pair.json").read_bytes())
        self.assertIs(paired["prearmed_output_deadlines"], True)
        for role in ("genuine", "cover"):
            with self.subTest(role=role), tarfile.open(fixture / f"{role}.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"{role}/{name}").read()

                report = json.loads(member("session/summary.json"))
                stage, guard = report["staged_publication"], report["writer_retirement"]
                supervisor = json.loads(member("session/notification-reader.json"))["pid"]
                self.assertEqual(paired["closed_source_reads"][role], [3, 0])
                with tempfile.TemporaryDirectory() as tmp:
                    path = Path(tmp)
                    for tid in (supervisor, stage["closed_source_tid"], stage["retirement_tid"]):
                        name = f"checkpoint.timer.{tid}"
                        (path / name).write_bytes(member(name))
                    check(path, supervisor, stage, guard)
                    setup = path / f"checkpoint.timer.{supervisor}"
                    original = setup.read_bytes()
                    for name in ("publication_timer_fd", "retirement_timer_fd"):
                        with self.subTest(deadline=name):
                            expected = f"timerfd_settime({stage[name]}, TFD_TIMER_ABSTIME,".encode()
                            self.assertEqual(original.count(expected), 1)
                            altered = original.replace(expected, expected.replace(b"TFD_TIMER_ABSTIME", b"0"))
                            setup.write_bytes(altered)
                            with self.assertRaises(ValueError):
                                check(path, supervisor, stage, guard)
