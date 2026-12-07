import unittest

from check_genuine_frame import frame_write_instructions


class FrameWriteCostTest(unittest.TestCase):
    # Pinned cancellable route. The native binary audit independently counts
    # the instructions in each reachable block on this route.
    costs = dict(routes={"cancellable": dict(complete=117, extra_short=92, extra_eintr=127)},
                 os_table_install=8)

    def cost(self, returns, installs=0):
        return frame_write_instructions(self.costs, returns, "cancellable", table_installs=installs)

    def test_completed_paths(self):
        self.assertEqual(self.cost([17]), 117)
        for first in range(1, 17):
            self.assertEqual(self.cost([first,17-first]), 209)
            for returns in ([-4,first,17-first], [first,-4,17-first]):
                self.assertEqual(self.cost(returns), 336)
                self.assertEqual(self.cost(returns, 1), 344)
        self.assertEqual(self.cost([1]*17), 117 + 16*92)
        self.assertEqual(self.cost([-4,-4,17], 1), 117 + 2*127 + 8)

    def test_incomplete_or_unclassified_return(self):
        for returns in ([], [0], [-4], [-5], [16], [18], [16,2], [17,-4], [True,16]):
            with self.subTest(returns=returns), self.assertRaises(ValueError):
                self.cost(returns)
        for installs in (-1, True, 2):
            with self.subTest(installs=installs), self.assertRaises(ValueError):
                self.cost([-4,17], installs)
