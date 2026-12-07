from fractions import Fraction
import unittest

from read_history_law import Round, Tape, distinguishing_gap, partial_gap_bound, transcript_tickets


def environment(history):
    if len(history) == 2:
        return None
    return ("request", b"next")


def host(public, signal):
    return 5 if not public else (12 if public[-1][1][0] >= 4 else 1)


def step(state, request, action, coin):
    return state, ("read", (action, coin), None, False), (b"delivery",)


def row(request, tick, got, private=(b"delivery",)):
    return Round(b"next", got, ("read", (request, tick), None, False), private)


class HistoryLaw(unittest.TestCase):
    def setUp(self):
        self.a = (row(5, 1, 4), row(12, 2, 12))
        self.b = (row(5, 1, 5), row(12, 2, 11))
        self.tape = Tape(1, None, (1, 2))

    def gap(self, weights, tapes):
        return distinguishing_gap(weights, tapes, 1, environment, host, step)

    def test_independent_marginals(self):
        self.assertEqual(self.gap({self.a: 5, self.b: 12}, [self.tape]), (0, frozenset()))
        self.assertEqual(self.gap({self.a: 1, self.b: 1}, [self.tape]),
                         (Fraction(7, 34), {self.a}))
        self.assertEqual(self.gap({self.a: 1}, [self.tape]), (Fraction(12, 17), {self.a}))

    def test_ideal_only_history_and_unconsumed_coins(self):
        tapes = [Tape(2, None, (1, 2, 9)), Tape(1, None, (1, 3))]
        self.assertEqual(self.gap({self.a: 5, self.b: 12}, tapes), (Fraction(1, 3), {self.a, self.b}))

    def test_private_reply_stop_signal_and_tick(self):
        def tickets(h, tape):
            return transcript_tickets(h, tape, 1, environment, host, step)
        self.assertEqual(tickets(self.a[:1], self.tape), 0)
        self.assertEqual(tickets(self.a[:1], Tape(1, None, (1,))), 5)
        self.assertEqual(tickets((row(5, 1, 4, ()), self.a[1]), self.tape), 0)
        self.assertEqual(tickets((row(5, 8, 4), self.a[1]), self.tape), 0)
        self.assertEqual(tickets((Round(b"other", 4, self.a[0].residual, self.a[0].private),), self.tape), 0)

    def test_incomplete_evidence(self):
        self.assertEqual(partial_gap_bound({self.a: Fraction(1, 2)}, {self.a: Fraction(5, 17)}), Fraction(12, 17))
        self.assertEqual(partial_gap_bound({self.a: 1}, {self.b: 1}), 1)
        with self.assertRaises(ValueError):
            partial_gap_bound({self.a: 1, self.b: 1}, {})
