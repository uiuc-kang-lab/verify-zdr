import copy
import json
from pathlib import Path
import unittest

from host_task_lifecycle import replay
from private_completion_counts import exchange


class SerialTerminalCutoff(unittest.TestCase):
    def test_archived_late_exit_requires_exhausted_counter(self):
        path = Path(__file__).with_name("native-outer-caller-fixture") / "admitted"
        host = json.loads((path / "host.json").read_bytes())
        original = json.loads((path / "host-lifecycle.json").read_bytes())
        tasks = replay(original)
        proxy, = (k for k, task in tasks.items() if task["tid"] == host["input_proxy_tid"])
        teardown, = (k for k, task in tasks.items() if task["tid"] == host["recipient_teardown_cli_pid"])
        terminal = tasks[proxy]["instructions"]
        for before, after, accepted in (
            (terminal, terminal, True),
            (terminal - 1, terminal, False),
            (terminal - 1, terminal - 1, False),
        ):
            with self.subTest(before=before, after=after):
                trace = copy.deepcopy(original)
                sample = trace["birth_samples"][teardown - 1]
                for phase, count in (("before", before), ("after", after)):
                    row, = (row for row in sample[phase] if row[0] == proxy)
                    row[1] = count
                replay(trace)
                if accepted:
                    exchange(trace, host, host["public_challenge"])
                else:
                    with self.assertRaisesRegex(ValueError, "retirement unfinished"):
                        exchange(trace, host, host["public_challenge"])


if __name__ == "__main__":
    unittest.main()
