"""Exact finite-law V3 score for an environment, host and base ideal step."""
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import comb

from read_slack_forecast import BODY, matching_tickets, _natural


@dataclass(frozen=True)
class Round:
    signal: object
    returned: int
    # Other observations, optional (request size, return tick), cutoff, receive presence.
    residual: tuple
    private: tuple


@dataclass(frozen=True)
class Tape:
    weight: int
    state: object
    coins: tuple


def transcript_tickets(history, tape, slack, environment, host, step, *, continues=False):
    """Count tickets matching a terminal history or, with continues=True, an open prefix. Callbacks are pure."""
    state = tape.state
    public = ()
    reads = []
    for i, row in enumerate(history):
        if i >= len(tape.coins):
            return 0
        command = environment(history[:i])
        if command is None:
            return 0
        request, signal = command
        if signal != row.signal:
            return 0
        action = host(public, signal)
        state, residual, private = step(state, request, action, tape.coins[i])
        if residual != row.residual or private != row.private:
            return 0
        read = residual[1]
        reads.append((0 if read is None else read[0], row.returned))
        public += ((signal, (row.returned, residual)),)
    more = len(history) < len(tape.coins) and environment(history) is not None
    if more != continues:
        return 0
    return matching_tickets(slack, reads)


def distinguishing_gap(real_weights, ideal_tapes, slack, environment, host, step):
    """real_weights lists the complete real law. Return total variation and an attaining event."""
    ideal_tapes = tuple(ideal_tapes)
    real_total = sum(_natural(weight) for weight in real_weights.values())
    ideal_total = sum(_natural(t.weight) for t in ideal_tapes) * comb(BODY + _natural(slack), BODY)
    if not real_total or not ideal_total:
        raise ValueError("both laws need positive total weight")
    gap = Fraction()
    event = set()
    for history, weight in real_weights.items():
        if weight:
            ideal_count = sum(t.weight * transcript_tickets(history, t, slack, environment, host, step)
                              for t in ideal_tapes if t.weight)
            excess = Fraction(weight, real_total) - Fraction(ideal_count, ideal_total)
            if excess > 0:
                gap += excess
                event.add(history)
    return gap, frozenset(event)


def partial_gap_bound(real_lower, ideal_lower):
    """Upper bound from certified lower probabilities for distinct full histories."""
    for lower in (real_lower, ideal_lower):
        if any(type(p) not in (int, Fraction) or p < 0 for p in lower.values()):
            raise ValueError("expected nonnegative rational lower probabilities")
        if sum(lower.values()) > 1:
            raise ValueError("lower probabilities exceed one")
    return 1 - sum((min(p, ideal_lower.get(h, 0)) for h, p in real_lower.items()), Fraction())


@dataclass(frozen=True)
class StrategyCase:
    weight: Fraction
    real_weights: dict
    ideal_tapes: tuple
    environment: Callable
    host: Callable


def randomized_gap(cases, slack, step):
    """Exact gap when the environment and host retain their sampled strategy index."""
    cases = tuple(cases)
    if any(type(c.weight) not in (int, Fraction) or c.weight < 0 for c in cases):
        raise ValueError("expected nonnegative rational strategy weights")
    total = sum(c.weight for c in cases)
    if not total:
        raise ValueError("strategy law needs positive total weight")
    gap = Fraction()
    event = set()
    for seed, case in enumerate(cases):
        if case.weight:
            conditional, histories = distinguishing_gap(case.real_weights, case.ideal_tapes, slack,
                                                        case.environment, case.host, step)
            gap += case.weight * conditional
            event.update((seed, h) for h in histories)
    return gap / total, frozenset(event)
