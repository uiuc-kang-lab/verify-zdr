from collections import Counter
from fractions import Fraction
from itertools import combinations
import unittest

from read_history_law import Round, Tape, distinguishing_gap
from read_tape_law import horizon_bounds, real_histories, worst_case_horizon


def environment(history):
    return ("read", b"go")


def host(public, signal):
    return 0


def ideal_step(state, request, action, coin):
    return state, (coin, None, None, False), ()


def real_step(state, request, action, coin):
    next_state, residual, private = ideal_step(state, request, action, coin)
    return next_state, 0, residual, private


def tapes(*rows):
    return [Tape(weight, None, coins) for weight, coins in rows]


class ReadHorizon(unittest.TestCase):
    def bounds(self, left, right, depth, env=environment):
        return horizon_bounds(left, right, 0, env, host, real_step, ideal_step, depth)

    def test_interval_contains_exact_gap_and_shrinks(self):
        # Three of four runs end together at row one. The rest continue.
        left = tapes((3, (0,)), (1, (1, 2)))
        for last, expected in [(2, 0), (3, Fraction(1, 4))]:
            right = tapes((3, (0,)), (1, (1, last)))
            weights = real_histories(left, environment, host, real_step)
            exact, _ = distinguishing_gap(weights, right, 0, environment, host, ideal_step)
            self.assertEqual(exact, expected)
            self.assertEqual(self.bounds(left, right, 0), (0, 1))
            self.assertEqual(self.bounds(left, right, 1), (0, Fraction(1, 4)))
            self.assertEqual(self.bounds(left, right, 2), (exact, exact))

    def test_only_common_continuing_prefixes_cost_uncertainty(self):
        left = tapes((1, (0,)), (1, (1, 9)))
        right = tapes((1, (0,)), (1, (2, 9)))
        self.assertEqual(self.bounds(left, right, 1), (Fraction(1, 2), Fraction(1, 2)))
        self.assertEqual(self.bounds(tapes((1, (0,))), tapes((1, (0, 1))), 1), (1, 1))
        self.assertEqual(self.bounds(left, right, 0, lambda _: None), (0, 0))

    def test_adaptive_read_tickets_against_complete_histories(self):
        def env(history):
            return None if history and history[0].returned < 5 else ("request", b"go")
        def choose(public, signal):
            return 12 if public else 5
        def ideal(state, request, size, coin):
            return state, ("read", (size, coin), None, False), ()
        def actual(state, request, size, coin):
            tick, count = coin
            state, residual, private = ideal(state, request, size, tick)
            return state, count, residual, private
        left = tapes((2, ((7, 4), (8, 12))), (3, ((7, 5), (8, 11))))
        right = tapes((1, (7,)), (3, (7, 8)))
        real = real_histories(left, env, choose, actual)
        for slack in (1, 2):
            ideal_weights = Counter()
            for tape in right:
                for holes in combinations(range(16 + slack), slack):
                    history = ()
                    offset = 0
                    for size, tick in zip((5, 12), tape.coins):
                        if env(history) is None:
                            break
                        count = sum(i not in holes for i in range(offset, min(offset + size, 16 + slack)))
                        history += (Round(b"go", count, ("read", (size, tick), None, False), ()),)
                        offset += size
                    ideal_weights[history] += tape.weight
            for depth in (0, 1, 2, 10**50):
                def project(weights):
                    prefixes = Counter()
                    for history, weight in weights.items():
                        prefixes[history[:depth], len(history) > depth] += Fraction(weight, sum(weights.values()))
                    return prefixes
                a, b = project(real), project(ideal_weights)
                shared = {key: min(weight, b[key]) for key, weight in a.items()}
                expected = 1 - sum(shared.values()), 1 - sum(v for (_, more), v in shared.items() if not more)
                self.assertEqual(horizon_bounds(left, right, slack, env, choose, actual, ideal, depth), expected)

    def test_horizon_does_not_execute_next_step(self):
        sentinel = object()
        def checked(state, request, action, coin):
            if coin is sentinel:
                self.fail("executed a step beyond the horizon")
            return ideal_step(state, request, action, coin)
        def actual(*args):
            state, row, private = checked(*args)
            return state, 0, row, private
        law = tapes((1, (0, sentinel)))
        menus = lambda h: (None, ("read", b"go"))
        self.assertEqual(worst_case_horizon(law, law, 0, menus, lambda *_: (0,), actual, checked, 1),
                         (0, 1))
