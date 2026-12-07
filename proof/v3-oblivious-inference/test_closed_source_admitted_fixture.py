import json
from pathlib import Path
import re
import tarfile
import tempfile
import unittest

from staged_dispatch import check_closed_source_trace


class ClosedSourceAdmittedFixtureTest(unittest.TestCase):
    def test_both_roles_read_three_then_eof_and_publish_three(self):
        folder = Path(__file__).parent / "closed-source-admitted-fixture"
        pair = json.loads((folder / "pair.json").read_bytes())
        self.assertEqual(pair["closed_source_reads"], {"genuine": [3, 0], "cover": [3, 0]})
        for role in ("genuine", "cover"):
            with self.subTest(role=role), tarfile.open(folder / f"{role}.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"{role}/{name}").read()

                report = json.loads(member("session/summary.json"))
                reader = json.loads(member("session/notification-reader.json"))
                staged = report["staged_publication"]
                self.assertEqual((report["readiness"]["bit"], staged["bytes"]), (1, 3))
                with tempfile.TemporaryDirectory() as tmp:
                    directory = Path(tmp)
                    trace = directory / f"checkpoint.timer.{staged['closed_source_tid']}"
                    supervisor = directory / f"checkpoint.timer.{reader['pid']}"
                    original = member(trace.name).decode()
                    supervisor.write_bytes(member(supervisor.name))
                    trace.write_text(original)
                    check_closed_source_trace(directory, reader["pid"], staged)
                    mutations = (
                        (r"(0x401\)\s+= )0x3", r"\g<1>0x2"),
                        (r"(0x1\)\s+= )0\n", r"\g<1>0x1\n"),
                        (r"(^write\(.+, )0x3\)(\s+= 0x3)", r"\g<1>0x2)\2"),
                        (r"(^write\([^\n]+\nclose\(\d+\)\s+= )0", r"\g<1>-1"),
                    )
                    for pattern, replacement in mutations:
                        with self.subTest(mutation=pattern):
                            changed, count = re.subn(
                                pattern, replacement, original, flags=re.MULTILINE, count=1
                            )
                            self.assertEqual(count, 1)
                            trace.write_text(changed)
                            with self.assertRaises(ValueError):
                                check_closed_source_trace(directory, reader["pid"], staged)
