import copy
import json
from pathlib import Path
import unittest

import startup_count_grants as grants


class StartupGrantTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(Path(__file__).with_name("startup-count-grants-fixture.json").read_text())

    def test_archived_host_outcome(self):
        self.assertEqual(grants.validate(self.report), dict(fresh_execs=96, grants=512, pmu_mismatches=512))
        with self.assertRaisesRegex(ValueError, "PMU differs"):
            grants.validate(self.report, require_match=True)

    def test_incomplete_or_ambiguous(self):
        for mutate in (lambda r: r["rows"].pop(),
                       lambda r: r["rows"].append(r["rows"][0]),
                       lambda r: r["rows"][0]["counts"].__setitem__(0, 3),
                       lambda r: r["rows"][0]["paused"][0].__setitem__(0, 1),
                       lambda r: r["rows"][0]["pmu"][0].__setitem__(2, 0)):
            report = copy.deepcopy(self.report)
            mutate(report)
            with self.assertRaises(ValueError):
                grants.validate(report)

    def test_exact_pmu_gate_accepts_matching_synthetic_control(self):
        report = copy.deepcopy(self.report)
        for row in report["rows"]:
            previous = 0
            for count, counters in zip(row["counts"], row["pmu"]):
                counters[0] = count - previous
                previous = count
        self.assertEqual(grants.validate(report, require_match=True)["pmu_mismatches"], 0)


if __name__ == "__main__":
    unittest.main()
