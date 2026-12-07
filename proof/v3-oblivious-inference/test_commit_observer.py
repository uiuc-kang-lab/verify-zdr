"""The cutoff can fall inside a short send whose count is still unknown."""
import unittest

from commit_observer import response_prefix


class ResponsePrefixTest(unittest.TestCase):
    def test_short_send_spanning_cut(self):
        # A 50-byte response is accepted in two sends. The EOF observation
        # is a later call outside the response phase.
        trace = {
            "phases": [dict(phase="response",header_recv_returns=[4],
                            payload_recv_returns=[46],frame_send_returns=[7,43])],
            "observer_monotonic_brackets_ns": [[0,1],[2,3],[4,8],[10,15],[16,19]],
        }
        for cutoff,expected in [(4,0),(5,50),(8,50),(9,7),(10,7),(11,50),(20,50)]:
            with self.subTest(cutoff=cutoff):
                self.assertEqual(response_prefix(trace,cutoff),expected)
