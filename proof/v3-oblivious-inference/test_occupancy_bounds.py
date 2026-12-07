import itertools
import unittest
from fractions import Fraction

from occupancy_bounds import compare, occupancy_interval


class OccupancyBoundsTests(unittest.TestCase):
    def test_small_laws_against_all_pairings(self):
        for n in range(1, 5):
            marginals = list(itertools.combinations_with_replacement(range(3), n))
            for a, r in itertools.product(marginals, repeat=2):
                sides = [[(x, 1) for x in side] for side in (a, r)]
                outcomes = [Fraction(sum(i > j for i, j in zip(a, perm)), n)
                            for perm in set(itertools.permutations(r))
                            if all(i != j or i == 0 for i, j in zip(a, perm))]
                if outcomes:
                    self.assertEqual(occupancy_interval(*sides), (min(outcomes), max(outcomes)))
                else:
                    with self.assertRaises(ValueError):
                        occupancy_interval(*sides)

    def test_forced_equal_rates(self):
        arm = dict(admission=[[1, 1], [2, 1]], read=[[1, 1], [2, 1]])
        self.assertEqual(compare(arm, arm)['occupancy_advantage_upper'], '0')

    def test_unequal_rates_with_different_arm_totals(self):
        left = dict(admission=[[1, 49], [2, 51]], read=[[1, 51], [2, 49]])
        right = dict(admission=[[1, 1], [2, 1]], read=[[1, 1], [2, 1]])
        self.assertEqual(compare(left, right), {
            'left': ['51/100', '51/100'], 'right': ['1/2', '1/2'],
            'occupancy_advantage_upper': '1/100'})

    def test_interval_continuation_against_all_half_grid_tests(self):
        grid = [Fraction(0), Fraction(1, 2), Fraction(1)]
        intervals = list(itertools.combinations_with_replacement(grid, 2))
        for (a, b), (c, d), e0, e1 in itertools.product(intervals, intervals, grid, grid):
            value = compare({'pending_interval': list(map(str, (a, b)))},
                            {'pending_interval': list(map(str, (c, d)))},
                            {'empty': str(e0), 'pending': str(e1)})
            worst = max(abs((1-p)*x0+p*x1-((1-q)*y0+q*y1))
                        for p, q in itertools.product(grid, repeat=2) if a <= p <= b and c <= q <= d
                        for x0, x1, y0, y1 in itertools.product(grid, repeat=4)
                        if (p == 1 or q == 1 or abs(x0-y0) <= e0)
                        and (p == 0 or q == 0 or abs(x1-y1) <= e1))
            self.assertEqual(Fraction(value['continuation_advantage_upper']), worst)

    def test_invalid_interval_or_gap(self):
        arm = {'pending_interval': [0, 1]}
        for invalid in ([1, 0], ['1/0', 1], [-1, 0], '01', [0.3, 1]):
            with self.assertRaises(ValueError):
                compare({'pending_interval': invalid}, arm)
        with self.assertRaises(ValueError):
            compare(arm, arm, {'typo': 0})

    def test_no_evidence_on_pending_continuations(self):
        left = {'pending_interval': ['0.49', '0.51']}
        right = {'pending_interval': ['0.495', '0.505']}
        result = compare(left, right, {'empty': '0.02'})
        self.assertEqual(result['continuation_advantage_upper'], '2599/5000')

    def test_reach_and_occupancy_as_joint_masses(self):
        arm = {'pending_interval': ['1/4', '1/4']}
        result = compare(arm, {'pending_interval': ['1/2', '1/2']},
                         {'empty': 0, 'pending': 0},
                         {'left': 1, 'right': '1/2'})
        # Real masses (3/4,1/4); ideal (1/4,1/4); outside is unrestricted.
        self.assertEqual(result['stopped_advantage_upper'], '1/2')
        for a, b, expected in [(0, 1, '1'), (1, 1, '0')]:
            self.assertEqual(compare(arm, arm, {'empty': 0, 'pending': 0},
                                     {'left': a, 'right': b})['stopped_advantage_upper'], expected)

    def test_reach_rectangles_against_all_grid_laws(self):
        grid = [Fraction(0), Fraction(1, 2), Fraction(1)]
        for a, b in itertools.product(grid, repeat=2):
            result = compare({'pending_interval': [0, '1/2']}, {'pending_interval': ['1/2', 1]},
                             {'empty': '1/2', 'pending': 0}, {'left': str(a), 'right': str(b)})
            worst = max(1 - min(l*(1-p), r*(1-q))/2 - min(l*p, r*q)
                        for l, r, p, q in itertools.product(grid, repeat=4)
                        if l >= a and r >= b and p <= grid[1] <= q)
            self.assertEqual(Fraction(result['stopped_advantage_upper']), worst)
