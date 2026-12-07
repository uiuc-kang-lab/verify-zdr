"""Finite model checking for the V3 read game with separately weighted tapes."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import islice
from math import comb

from read_history_law import Round, distinguishing_gap, transcript_tickets
from read_slack_forecast import BODY, _natural


def _real_outcomes(tapes, environment, host, step, depth=None):
    for tape in tapes:
        if not _natural(tape.weight):
            continue
        state = tape.state
        history, public = (), ()
        for coin in islice(tape.coins, None if depth is None else min(depth, len(tape.coins))):
            command = environment(history)
            if command is None:
                break
            request, signal = command
            state, got, residual, private = step(state, request, host(public, signal), coin)
            history += (Round(signal, _natural(got), residual, private),)
            public += ((signal, (got, residual)),)
        more = (depth is not None and len(history) == depth and len(tape.coins) > depth
                and environment(history) is not None)
        yield history, more, tape.weight


def real_histories(tapes, environment, host, step):
    """Push real tapes through pure callbacks. A step returns state, count, residual, deliveries."""
    weights = Counter()
    for history, _, weight in _real_outcomes(tapes, environment, host, step):
        weights[history] += weight
    return weights


def horizon_bounds(real_tapes, ideal_tapes, slack, environment, host, real_step, ideal_step, depth):
    """Bound full-history TV without executing any step after depth, including at depth zero."""
    outcomes = Counter()
    for history, more, weight in _real_outcomes(real_tapes, environment, host, real_step, _natural(depth)):
        outcomes[history, more] += weight
    tapes = tuple(ideal_tapes)
    left = sum(outcomes.values())
    right = sum(_natural(t.weight) for t in tapes) * comb(BODY + _natural(slack), BODY)
    if not left or not right:
        raise ValueError("both laws need positive total weight")
    stopped, continuing = Fraction(), Fraction()
    for (history, more), weight in outcomes.items():
        count = sum(t.weight * transcript_tickets(history, t, slack, environment, host, ideal_step,
                                                   continues=more) for t in tapes if t.weight)
        shared = min(Fraction(weight, left), Fraction(count, right))
        if more:
            continuing += shared
        else:
            stopped += shared
    return 1 - stopped - continuing, 1 - stopped


class _Unassigned(Exception):
    def __init__(self, key, options):
        self.key = key
        self.options = tuple(options)
        if not self.options:
            raise ValueError("reachable policy menu must contain at least one choice")


@dataclass
class Maximum:
    gap: Fraction
    decisions: dict
    event: frozenset


def _policy_scores(commands, actions, evaluate):
    """Enumerate only the decisions queried by a prefix-based evaluator."""
    pending = [{}]
    while pending:
        decisions = pending.pop()

        def environment(history):
            key = ("environment", history)
            if key not in decisions:
                raise _Unassigned(key, commands(history))
            return decisions[key]

        def host(public, signal):
            key = ("host", public, signal)
            if key not in decisions:
                raise _Unassigned(key, actions(public, signal))
            return decisions[key]

        try:
            result = evaluate(environment, host)
        except _Unassigned as missing:
            for choice in reversed(missing.options):
                pending.append({**decisions, missing.key: choice})
            continue
        yield result, decisions


def worst_case_gap(real_tapes, ideal_tapes, slack, commands, actions, real_step, ideal_step):
    """Maximize over finite menus, returning an attaining policy and test."""
    left, right = tuple(real_tapes), tuple(ideal_tapes)

    def evaluate(environment, host):
        weights = real_histories(left, environment, host, real_step)
        return distinguishing_gap(weights, right, slack, environment, host, ideal_step)

    best = None
    for (gap, event), decisions in _policy_scores(commands, actions, evaluate):
        if best is None or gap > best.gap:
            best = Maximum(gap, decisions, event)
            if gap == 1:
                break
    return best


def worst_case_horizon(real_tapes, ideal_tapes, slack, commands, actions, real_step, ideal_step, depth):
    """Maximize each endpoint separately over the same admissible prefix policies."""
    left, right = tuple(real_tapes), tuple(ideal_tapes)

    def evaluate(environment, host):
        return horizon_bounds(left, right, slack, environment, host, real_step, ideal_step, depth)

    low, high = Fraction(), Fraction()
    for (lower, upper), _ in _policy_scores(commands, actions, evaluate):
        low, high = max(low, lower), max(high, upper)
        if low == 1:
            break
    return low, high
