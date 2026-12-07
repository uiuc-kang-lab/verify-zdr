import json
from pathlib import Path
import tempfile
import unittest

from dispatcher_sends import check, project


class DispatcherSendsTest(unittest.TestCase):
    def setUp(self):
        root = Path(__file__).parent / "pidfd-receipt-genuine-fixture"
        self.tasks = json.loads((root / "dispatcher-sends.json").read_bytes())
        self.pid = json.loads((root / "summary.json").read_bytes())["checkpoint_client_pid"]
        self.dispatch = json.loads((root / "replay.json").read_bytes())["prearmed"]

    def test_competitor_on_any_fd(self):
        for row in ([99, 1, 0, "EAGAIN"], [99, 8, 0, 1], [99, 1, 0, 1]):
            with self.subTest(row=row):
                calls = self.tasks[str(self.pid)]["sendto"]
                calls.append(row)
                with self.assertRaisesRegex(ValueError, "competing"):
                    check(self.tasks, self.pid, self.dispatch)
                calls.pop()

    def test_missing_worker(self):
        del self.tasks[str(self.dispatch["worker_tid"])]
        with self.assertRaisesRegex(ValueError, "task"):
            check(self.tasks, self.pid, self.dispatch)

    def test_interrupted_projection(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "trace"
            for line in ("sendto(0x5, 0x100, 0x1", "<... sendto resumed>) = 0x1",
                         "clone3({flags=CLONE_THREAD} <unfinished ...>"):
                with self.subTest(line=line):
                    path.write_text(line)
                    with self.assertRaisesRegex(ValueError, "unclassified"):
                        project(path)
