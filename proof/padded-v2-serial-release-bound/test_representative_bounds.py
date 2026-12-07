from fractions import Fraction as F
from itertools import product
import unittest

import representative_bounds as bounds


class RepresentativeBounds(unittest.TestCase):
    def test_contains_every_discrete_completion(self):
        grid = [F(0), F(1, 2), F(1)]
        for target, reference, ref_sim, target_sim in product(grid, repeat=4):
            exact_gap = reference - ref_sim
            for real_cap in (None, abs(target - reference)):
                got = bounds.compose((target, min(1, target+F(1,2))), (max(0, reference-F(1,2)), reference),
                                     (exact_gap-F(1,4), exact_gap+F(1,4)), (ref_sim, ref_sim),
                                     abs(target_sim-ref_sim), real_cap)
                self.assertLessEqual(got[0], target-target_sim)
                self.assertGreaterEqual(got[1], target-target_sim)

    def test_partial_target_rate_and_reference_sim_identification(self):
        self.assertEqual(bounds.compose((F(3,4), F(1)), bounds.UNIT, bounds.SIGNED,
                                        (F(0), F(1,4)), F(1,8)), (F(3,8), F(1)))

    def test_rejects_incompatible_reference_rates_and_difference(self):
        with self.assertRaisesRegex(ValueError, "contradict"):
            bounds.compose(bounds.UNIT, (F(0), F(0)), (F(1), F(1)), bounds.UNIT, F(0))
        with self.assertRaisesRegex(ValueError, "contradict"):
            bounds.compose((F(1), F(1)), (F(0), F(0)), bounds.SIGNED, bounds.UNIT, F(0), F(1,2))

    def test_real_cap_only_constrains_weighted_host_shift(self):
        weights = {"left": 1, "right": 1}
        zero, one = {"lower":"0","upper":"0"}, {"lower":"1","upper":"1"}
        by_host = {}
        checked = {"per_tape":{}}
        for tape, ref, target in (("left", zero, one), ("right", one, zero)):
            by_host[tape] = {"by_arm":{"reference_real":ref, "target_real":target}}
            checked["per_tape"][tape] = {"gap_upper":"0"}
        half = {"lower":"1/2","upper":"1/2"}
        audit = {"by_host_tape":by_host, "reviewed_real_gap_upper":"0",
                 "by_arm":{"target_real":half,"reference_real":half}}
        got, details = bounds.evaluate(checked, (F(0), F(0)), audit,
                                       {t:{"unresolved_simulator_gap_upper":"0"} for t in weights}, weights)
        self.assertEqual(got, (F(0),F(0)))
        self.assertEqual(details["by_host_tape"]["left"], one)
        self.assertEqual(details["by_host_tape"]["right"], {"lower":"-1","upper":"-1"})
