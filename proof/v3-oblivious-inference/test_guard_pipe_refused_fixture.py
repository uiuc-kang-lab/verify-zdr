import json
import re
from pathlib import Path
import tarfile
import tempfile
import unittest

from check_public_deadlines import check


class GuardPipeRefusedFixtureTest(unittest.TestCase):
    def test_both_refused_guard_origins(self):
        fixture = Path(__file__).parent / "guard-pipe-refused-fixture"
        paired = json.loads((fixture / "pair.json").read_bytes())
        self.assertIs(paired["duplicated_pipe_guard"], True)
        for role in ("genuine", "cover"):
            with self.subTest(role=role), tarfile.open(fixture / f"{role}.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"{role}/{name}").read()

                report = json.loads(member("session/summary.json"))
                stage, guard = report["staged_publication"], report["writer_retirement"]
                supervisor = json.loads(member("session/notification-reader.json"))["pid"]
                self.assertEqual(paired["closed_source_reads"][role], [0, 0])
                with tempfile.TemporaryDirectory() as tmp:
                    path = Path(tmp)
                    for tid in (supervisor, stage["closed_source_tid"], stage["retirement_tid"]):
                        name = f"checkpoint.timer.{tid}"
                        (path / name).write_bytes(member(name))
                    self.assertIs(check(path, supervisor, stage, guard, []), True)
                    setup = path / f"checkpoint.timer.{supervisor}"
                    original = setup.read_bytes()
                    staged_trace = (path / f"checkpoint.timer.{stage['closed_source_tid']}").read_bytes()
                    output = re.search(rb"^write\((0x[0-9a-f]+),", staged_trace, re.MULTILINE)
                    self.assertIsNotNone(output)
                    writer = str(int(output[1], 16)).encode()
                    dup = re.search(
                        rb"^fcntl\(" + writer + rb", F_DUPFD_CLOEXEC, 0\)\s+= "
                        + str(stage["retirement_guard_fd"]).encode() + rb"$", original, re.MULTILINE
                    )
                    self.assertIsNotNone(dup)
                    for operation, pattern, replacement in (
                        ("duplicate", re.escape(dup[0]), b"fcntl(-1, F_DUPFD_CLOEXEC, 0) = -1"),
                        ("pipe creation", rb"^pipe2\(\[\d+, " + writer + rb"\], O_CLOEXEC\)\s+= 0$",
                         b"pipe2([-1, -1], O_CLOEXEC) = -1"),
                    ):
                        with self.subTest(operation=operation):
                            altered, count = re.subn(pattern, replacement, original, flags=re.MULTILINE)
                            self.assertGreaterEqual(count, 1)
                            setup.write_bytes(altered)
                            with self.assertRaises(ValueError):
                                check(path, supervisor, stage, guard, [])
                    pipe = re.search(
                        rb"^pipe2\(\[(\d+), " + writer + rb"\], O_CLOEXEC\)\s+= 0$",
                        original, re.MULTILINE
                    )
                    self.assertIsNotNone(pipe)
                    reader = hex(int(pipe[1])).encode()
                    eof = rb"^(read\(" + reader + rb", 0x[0-9a-f]+, 0x1\)\s+= )0$"
                    altered, count = re.subn(eof, rb"\g<1>0x1", original, flags=re.MULTILINE)
                    self.assertGreaterEqual(count, 1)
                    setup.write_bytes(altered)
                    with self.assertRaisesRegex(ValueError, "recipient read differs"):
                        check(path, supervisor, stage, guard, [])
