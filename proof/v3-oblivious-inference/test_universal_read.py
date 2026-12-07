from fractions import Fraction
from itertools import combinations, product
from math import comb
from unittest import TestCase
from unittest.mock import patch

from read_slack_forecast import ReadForecast, universal_floor


class UniversalRead(TestCase):
    def test_floor_against_independent_position_subsets(self):
        for widths in product(range(3), repeat=3):
            for counts in product(*(range(w + 1) for w in widths)):
                reads = tuple(zip(widths, counts))
                y = sum(counts)
                if not y:
                    self.assertEqual(universal_floor(reads), Fraction(1, 17))
                    continue
                last = max(i for i, count in enumerate(counts) if count)
                end = sum(widths[:last]) + counts[last]
                subsets = list(combinations(range(end), y))
                matches = 0
                for positions in subsets:
                    got = tuple(sum(sum(widths[:i]) <= p < sum(widths[:i+1]) for p in positions)
                                for i in range(3))
                    matches += got == counts
                level = (end - y + 1).bit_length() - 1
                chance = Fraction(matches, 17 * (1 << (2 * level + 1)) * len(subsets))
                self.assertEqual(universal_floor(reads), chance)
                self.assertEqual(universal_floor(reads + ((16, 0),) * 10), chance)
                deck_matches = 0
                for ticket in range(comb(end, y)):
                    deck = ReadForecast(end - y, ticket, body=y)
                    deck_matches += tuple(deck.read(w) for w in widths) == counts
                    self.assertEqual(deck.read(16), 0)
                self.assertEqual(deck_matches, matches)

    def test_sampling_and_invalid_counts(self):
        with patch("read_slack_forecast.randbelow", side_effect=[1, 1, 0, 1, 0]):
            deck = ReadForecast.universal()
            self.assertEqual((deck.yes, deck.no, deck.ticket), (1, 2, 0))
        self.assertEqual(universal_floor([(17, 17)]), 0)
        self.assertEqual(universal_floor([(16, 16), (1, 1)]), 0)
        self.assertGreater(universal_floor([(1, 0)] * 1000 + [(1, 1)]), 0)

    def test_observed_offer_and_close(self):
        from read_slack_forecast import BodyReadPhase, capped_floor, mixed_floor
        for wait in (0, 1, 1000):
            phase = BodyReadPhase()
            events = ([(1, 0, "keep")] * wait +
                      [(0, 0, "offer"), (0, 0, "offer"), (1, 1, "keep"),
                       (0, 0, "close"), (0, 0, "offer"), (1, 0, "keep")])
            rows = [(n, got, phase.advance(marker)) for n, got, marker in events]
            self.assertEqual(capped_floor(rows), Fraction(1, 34))
            deck = ReadForecast(0, 0, body=1)
            self.assertEqual([deck.read(n, capacity=cap) for n, _, cap in rows],
                             [got for _, got, _ in rows])
        self.assertEqual(capped_floor([(1, 1, 0)]), 0)
        self.assertEqual(mixed_floor([(1, 1, 0)]), Fraction(1, 68))
        self.assertEqual(capped_floor([(3, 0, 1), (1, 1, 1)]), Fraction(1, 272))

    def test_mixed_publisher_keeps_initial_choice(self):
        from read_slack_forecast import MixedCapacityForecast
        for choice, expected in ((0, (1, 0)), (1, (0, 1))):
            with patch("read_slack_forecast.randbelow", side_effect=[choice, 1, 0, 0, 0]):
                forecast = MixedCapacityForecast()
                self.assertEqual((forecast.read(1, capacity=0), forecast.read(1, capacity=1)), expected)
