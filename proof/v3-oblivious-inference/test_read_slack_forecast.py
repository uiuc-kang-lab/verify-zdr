import unittest
from collections import Counter
from math import comb

from read_slack_forecast import ReadForecast, matching_tickets


class ReadSlack(unittest.TestCase):
    def test_unit_requests_exhaust_support(self):
        for slack in range(4):
            total = comb(16 + slack, slack)
            paths = set()
            for ticket in range(total):
                sim = ReadForecast(slack, ticket)
                path = tuple(sim.read(1) for _ in range(16 + slack))
                self.assertEqual(sum(path), 16)
                paths.add(path)
            self.assertEqual(len(paths), total)

    def test_exact_mass_on_adaptive_paths(self):
        for slack in range(4):
            paths = Counter()
            for ticket in range(comb(16 + slack, slack)):
                sim = ReadForecast(slack, ticket)
                reads = [(0, sim.read(0)), (5, sim.read(5))]
                if reads[-1][1] != 4:
                    for request in (12, 200, 3):
                        reads.append((request, sim.read(request)))
                paths[tuple(reads)] += 1
            for path, mass in paths.items():
                self.assertEqual(matching_tickets(slack, path), mass)

    def test_slack_examples(self):
        self.assertEqual(matching_tickets(1, [(5, 4), (12, 12)]), 5)
        self.assertEqual(matching_tickets(1, [(5, 5), (12, 11)]), 12)
        self.assertEqual(matching_tickets(1, [(2, 0)]), 0)
        self.assertEqual(matching_tickets(1, [(5, 5)]), 12)
        self.assertEqual(matching_tickets(0, [(4, 4), (30, 12), (99, 0)]), 1)
