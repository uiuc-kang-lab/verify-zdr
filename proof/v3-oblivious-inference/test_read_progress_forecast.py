"""Cross-check the read-only horizon against weak compositions of 16."""
from collections import Counter
from itertools import product
from math import comb
import unittest


def predict(requests, horizon, ticket, *, finish=False):
    left = 16
    for request in requests:
        if request and horizon == 0 and finish:
            got = min(left, request)
            left -= got
            finish = False
            yield got
            continue
        if request == 0 or horizon == 0:
            yield 0
            continue
        horizon -= 1
        for got in range(min(left, request) + 1):
            width = comb(left - got + horizon, horizon)
            if ticket < width:
                break
            ticket -= width
        else:
            got, ticket = 0, 0
        yield got
        left -= got


class ReadProgressForecast(unittest.TestCase):
    def test_all_amounts_and_stalls(self):
        for horizon in range(4):
            total = comb(16 + horizon, horizon)
            observations = Counter(tuple(predict([16] * horizon, horizon, ticket))
                                   for ticket in range(total))
            expected = {p for p in product(range(17), repeat=horizon) if sum(p) <= 16}
            self.assertEqual(set(observations), expected)
            self.assertEqual(set(observations.values()), {1})

    def test_short_requests_and_tail(self):
        total = comb(18, 2)
        paths = {tuple(predict([0, 2, 0, 3, 16, 1], 2, k)) for k in range(total)}
        self.assertEqual(paths, {(0, a, 0, b, 0, 0) for a in range(3) for b in range(4)})

    def test_host_stops_or_changes_request_after_first_count(self):
        paths = set()
        for k in range(comb(18, 2)):
            requests = [16]
            reads = predict(requests, 2, k)
            first = next(reads)
            if first % 2:
                requests.append(first)
            paths.add((first, *reads))
        expected = {(a,) for a in range(0, 17, 2)}
        expected.update((a, b) for a in range(1, 17, 2) for b in range(min(a, 16-a)+1))
        self.assertEqual(paths, expected)

    def test_finish_candidate(self):
        for reads in range(1, 5):
            n = comb(15 + reads, reads - 1)
            paths = {tuple(predict([16] * reads, reads - 1, k, finish=True)) for k in range(n)}
            self.assertEqual(len(paths), n)
            self.assertTrue(all(sum(path) == 16 for path in paths))
        self.assertEqual(tuple(predict([0, 7, 16], 0, 0, finish=True)), (0, 7, 0))

    def test_public_capacity_forces_each_return(self):
        for requests in [(5, 11), (0, 4, 7, 5), (17,), (5, 12)]:
            paths = [p for p in product(*(range(min(r, 16) + 1) for r in requests)) if sum(p) == 16]
            if sum(min(r, 16) for r in requests) == 16:
                self.assertEqual(paths, [tuple(min(r, 16) for r in requests)])
            else:
                self.assertEqual(set(paths), {(4, 12), (5, 11)})
