"""Independent finite-law checks for the archive calibration report."""
import itertools
import unittest

import header_calibration as cal


def exhaustive():
    labels = (b'a', b'b', b'c')
    cases = 0
    for a in itertools.product(range(3), repeat=len(labels)):
        total = sum(a)
        if not total:
            continue
        for b in itertools.product(range(3), repeat=len(labels)):
            other = sum(b)
            if not other:
                continue
            scaled = [l * other - r * total for l, r in zip(a, b)]
            # Independent definition: maximize the absolute gap over all events.
            worst = max(abs(sum(x for x, bit in zip(scaled, event) if bit))
                        for event in itertools.product((False, True), repeat=len(labels)))
            for lower in itertools.product(*(range(n + 1) for n in a)):
                got = cal.coverage(dict(zip(labels, lower)), dict(zip(labels, b)), total)
                if got['denominator'] != total * other or got['tv_upper_numerator'] < worst:
                    raise AssertionError((a, b, lower, got, worst))
                if lower == a and got['tv_upper_numerator'] != worst:
                    raise AssertionError((a, b, got, worst))
                cases += 1
    return cases


class PartialCoverageTests(unittest.TestCase):
    def test_exact_bounds_over_all_events(self):
        self.assertEqual(exhaustive(), 5590)

    def test_zero_partial_weight_and_unequal_totals(self):
        ref = {b'a': 1, b'b': 2}
        self.assertEqual(cal.coverage({}, ref, 5)['tv_upper_numerator'], 15)
        partial = cal.coverage({b'a': 2, b'b': 1, b'zero': 0}, ref, 5)
        self.assertEqual((partial['common_numerator'], partial['tv_upper_numerator']), (8, 7))

    def test_invalid_weight_and_label_rejected(self):
        for known, ref, total in (({}, {}, 1), ({b'x': 2}, {b'x': 1}, 1),
                                  ({b'x': True}, {b'x': 1}, 1), ({}, {b'x': -1}, 2),
                                  ({}, {'not bytes': 1}, 2), ({}, {b'x': 1}, 0)):
            with self.subTest(known=known, ref=ref, total=total), self.assertRaises(ValueError):
                cal.coverage(known, ref, total)
