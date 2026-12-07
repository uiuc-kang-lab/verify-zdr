import unittest
from fractions import Fraction
from itertools import product

from read_history_law import Tape, distinguishing_gap
from read_tape_law import real_histories, worst_case_gap


def actions(public, signal):
    return (0, 1) if public else (0,)


def base_step(state, request, action, coin):
    if state is None:
        return coin, ("first", None, None, False), (coin,)
    return state, (("tick", 0), None, None, False), ()


def actual_step(state, request, action, coin):
    new, residual, deliveries = base_step(state, request, action, coin)
    if state is not None:
        residual = (("tick", int(state == action)), None, None, False)
    return new, 0, residual, deliveries


def commands(signals):
    def menu(history):
        if not history:
            return (None, ("read", b"start"))
        if len(history) == 1:
            return (None, *(("read", signal) for signal in signals))
        return (None,)
    return menu


class TapeLaw(unittest.TestCase):
    def setUp(self):
        self.tapes = [Tape(1, None, (bit, 0)) for bit in (0, 1)]

    def test_merged_tapes_and_unused_suffix(self):
        tapes = self.tapes + [Tape(3, None, (0, 9)), Tape(0, None, ("unused",))]
        weights = real_histories(tapes, lambda h: None if h else (0, b"go"), lambda *_: 0, actual_step)
        self.assertEqual(len(weights), 2)
        self.assertEqual({h[0].private: w for h, w in weights.items()}, {(0,): 4, (1,): 1})

    def test_against_complete_policy_tables(self):
        for signals, expected in [((b"go",), Fraction(1, 2)), ((b"go", b"other"), 1)]:
            menu = commands(signals)
            result = worst_case_gap(self.tapes, self.tapes, 0, menu, actions, actual_step, base_step)
            gaps = [0]  # Immediate stop.
            for choices in product((None, *(("read", s) for s in signals)), repeat=2):
                def env(h):
                    if not h:
                        return ("read", b"start")
                    return choices[h[0].private[0]] if len(h) == 1 else None
                for guesses in product((0, 1), repeat=len(signals)):
                    def host(public, signal):
                        return guesses[signals.index(signal)] if public else 0
                    real = real_histories(self.tapes, env, host, actual_step)
                    gaps.append(distinguishing_gap(real, self.tapes, 0, env, host, base_step)[0])
            self.assertEqual(max(gaps), expected)
            self.assertEqual(result.gap, expected)
            def env_witness(h):
                return result.decisions.get(("environment", h), menu(h)[0])
            def host_witness(public, signal):
                return result.decisions.get(("host", public, signal), actions(public, signal)[0])
            real = real_histories(self.tapes, env_witness, host_witness, actual_step)
            self.assertEqual(distinguishing_gap(real, self.tapes, 0, env_witness, host_witness, base_step),
                             (expected, result.event))

    def test_terminal_policy_after_real_tape_ends(self):
        real = [Tape(1, None, (0,))]
        ideal = [Tape(1, None, (0, 1))]
        result = worst_case_gap(real, ideal, 0, commands((b"go",)), actions, actual_step, base_step)
        self.assertEqual(result.gap, 1)
        self.assertFalse(any(k[0] == "host" and k[1] for k in result.decisions))
