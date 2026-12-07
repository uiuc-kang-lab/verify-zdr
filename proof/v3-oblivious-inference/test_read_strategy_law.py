import unittest
from fractions import Fraction

from read_history_law import Round, StrategyCase, Tape, randomized_gap


def env(history):
    return None if history else ("request", b"go")


def step(state, request, action, coin):
    return state, ("clock", (1, action), None, False), ()


def history(tick):
    return (Round(b"go", 1, ("clock", (1, tick), None, False), ()),)


def case(weight, tick, actual):
    return StrategyCase(weight, actual, (Tape(1, None, (0,)),), env, lambda public, signal: tick)


class RandomizedGap(unittest.TestCase):
    def test_seed_prevents_cancellation(self):
        a, b = history(1), history(2)
        cases = [case(1, 2, {a: 1}), case(1, 1, {b: 1})]
        self.assertEqual(randomized_gap(cases, 0, step), (1, {(0, a), (1, b)}))

    def test_exact_weighted_gap(self):
        a, b = history(1), history(2)
        cases = [case(1, 2, {a: 1, b: 1}), case(2, 1, {a: 5}), case(0, 1, {})]
        self.assertEqual(randomized_gap(cases, 0, step), (Fraction(1, 6), {(0, a)}))
        self.assertEqual(randomized_gap(cases[:1], 0, step)[0], Fraction(1, 2))

    def test_invalid_weights(self):
        for weights in [(0,), (-1, 2), (0.5, 0.5)]:
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                randomized_gap([case(w, 1, {}) for w in weights], 0, step)

    def test_off_support_actions_and_terminal_stop(self):
        def driver(state, request, action, coin):
            return state, ("read", (action, coin), None, False), ()

        def policy(other):
            def decide(public, signal):
                if not public:
                    return 5
                return 12 if public[-1][1][0] == 4 else other
            return decide

        def stop_at(n):
            return lambda h: None if len(h) >= n else ("request", b"go")

        first = Round(b"go", 4, ("read", (5, 1), None, False), ())
        full = (first, Round(b"go", 12, ("read", (12, 2), None, False), ()))
        def gap(h, n, other):
            x = StrategyCase(1, {h: 1}, (Tape(1, None, (1, 2)),), stop_at(n), policy(other))
            return randomized_gap([x], 1, driver)[0]

        self.assertEqual(gap(full, 2, 1), Fraction(12, 17))
        self.assertEqual(gap(full, 2, 16), Fraction(12, 17))
        self.assertEqual(gap((first,), 1, 16), Fraction(12, 17))
        self.assertEqual(gap((first,), 2, 16), 1)
