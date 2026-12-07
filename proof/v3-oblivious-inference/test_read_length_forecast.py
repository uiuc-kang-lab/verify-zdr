"""Exhaustively check the online ticket rule for a single 16-byte body."""
import unittest


def forecast(left, ticket, request, progress):
    if not progress:
        return 0, ticket
    for got in range(1, min(left, request) + 1):
        width = 1 << max(left - got - 1, 0)
        if ticket < width:
            return got, ticket
        ticket -= width
    return int(min(left, request) > 0), 0


class ReadLengths(unittest.TestCase):
    def test_every_partition_exactly_once(self):
        seen = set()
        for initial in range(1 << 15):
            left, ticket, cuts = 16, initial, 0
            while left:
                got, ticket = forecast(left, ticket, 16, True)
                self.assertLessEqual(1, got)
                left -= got
                if left:
                    cuts |= 1 << (left - 1)
            seen.add(cuts)
        self.assertEqual(seen, set(range(1 << 15)))

    def test_short_request_and_stall(self):
        self.assertEqual(forecast(16, 32767, 3, False), (0, 32767))
        self.assertEqual(forecast(16, 32767, 3, True), (1, 0))
        self.assertEqual(sum(forecast(16, k, 16, True)[0] == 3
                             for k in range(32768)), 4096)
