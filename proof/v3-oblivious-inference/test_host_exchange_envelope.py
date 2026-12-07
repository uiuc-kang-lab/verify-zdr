import copy
import json
import os
from pathlib import Path
import unittest

from host_exchange_envelope import analyze, certified

ARCHIVE = Path(__file__).with_name("recipient-pair-v2-fixture")
EXPECTED = {
    "admitted": (84, 91_082_020_205, 850_095, 3_656_784_886, 782_658, 55_134, 905_229),
    "refused": (85, 91_082_022_238, 852_107, 3_653_105_792, 782_332, 55_098, 907_205),
}


def inputs(name):
    p = ARCHIVE / ("counted-" + name)
    return tuple(json.loads((p / f).read_bytes()) for f in ("host-lifecycle.json", "host.json"))


class HostExchangeEnvelope(unittest.TestCase):
    def check_arm(self, arm, result):
        self.assertEqual(result["opening_event"], 70)
        self.assertEqual((result["closing_event"], result["instructions"]["before"],
                          *result["full_exchange_bounds"], result["other_crossing_after_root"],
                          result["other_crossing_after_three"], result["arbitrary_prefix_after_three"]),
                         EXPECTED[arm])
        self.assertEqual(result["members"]["inside"], [19, 20, 21])
        self.assertEqual([len(result["members"][k]) for k in ("before", "inside", "crossing", "after")],
                         [9, 3, 9, 7])

    def test_lifetime_bounds(self):
        for arm in EXPECTED:
            self.check_arm(arm, analyze(*inputs(arm)))

    def test_reject_wrong_role_and_ambiguous_proxy(self):
        record, host = inputs("admitted")
        wrong = copy.deepcopy(host)
        wrong["service"]["ProcessID"] = wrong["recipient"]["ProcessID"]
        with self.assertRaisesRegex(ValueError, "alias"):
            analyze(record, wrong)
        wrong = copy.deepcopy(record)
        # An extra root clone makes the proxy role ambiguous even if birth and PMU totals remain valid.
        next(row for row in wrong["events"] if row[0] == "fork" and row[2] == 2)[0] = "clone"
        with self.assertRaisesRegex(ValueError, "one proxy"):
            analyze(wrong, host)

    @unittest.skipUnless(os.getenv("V3_BOUND_RECIPIENT_VERIFIER") and os.getenv("V3_OFFER_VERIFIER"),
                         "set the enrolled completion and offer verifiers to check both signed epochs")
    def test_signed_epoch_join(self):
        results = certified(ARCHIVE, ARCHIVE / "guest-image.json", Path(os.environ["V3_BOUND_RECIPIENT_VERIFIER"]),
                            Path(os.environ["V3_OFFER_VERIFIER"]))
        for arm in EXPECTED:
            self.check_arm(arm, results[arm])
        self.assertEqual(len({results[arm][role + "_epoch"] for arm in EXPECTED
                              for role in ("service", "recipient")}), 4)
