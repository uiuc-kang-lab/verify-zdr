import itertools
import unittest

from measure_receipt_publication import analyze


class PublicationCountsTest(unittest.TestCase):
    def test_all_two_trial_integer_brackets(self):
        intervals = [(0, 0), (0, 1), (1, 1)]
        for spans in itertools.product(intervals, repeat=4):
            trials = [{arm: dict(receipt_ns=5, publication_ns=[5 + t for t in bounds])
                       for arm, bounds in zip(("genuine", "cover"), pair)}
                      for pair in (spans[:2], spans[2:])]
            report = analyze(dict(clock="CLOCK_MONOTONIC", trials=trials))
            gaps = []
            for a, b, c, d in itertools.product(*(range(lo, hi + 1) for lo, hi in spans)):
                gaps.append(abs(sum(x == 0 for x in (a, c)) - sum(x == 0 for x in (b, d))))
            self.assertEqual(max(gaps), report["maximum_possible_count_gap"])
            self.assertLessEqual(report["unavoidable_count_gap"], min(gaps))
            witness = report["witness_delays_ns"]
            values = [witness[arm][i] for i in (0, 1) for arm in ("genuine", "cover")]
            self.assertTrue(all(lo <= x <= hi for (lo, hi), x in zip(spans, values)))
            gap = abs(sum(x == 0 for x in values[::2]) - sum(x == 0 for x in values[1::2]))
            self.assertEqual(gap, report["witness_count_gap"])
