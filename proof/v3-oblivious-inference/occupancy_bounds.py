"""Sharp fixed-cut occupancy intervals for finite event-position marginals."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import runpy

transportation = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                                    'online-authentication-coverage/policy.py'))['transportation']


def histogram(rows):
    counts = {}
    for position, mass in rows:
        if any(type(x) is not int or x < 0 for x in (position, mass)):
            raise ValueError("positions and masses must be nonnegative integers")
        if mass:
            counts[position] = counts.get(position, 0) + mass
    return counts


def occupancy_interval(admission, read):
    a, r = histogram(admission), histogram(read)
    supply, demand = list(a.values()), list(r.values())
    total = sum(supply)
    if not total or total != sum(demand):
        raise ValueError("both marginals need the same positive total")
    allowed = [[i != j or i == 0 for j in r] for i in a]

    def maximum(pending):
        score = [[int((i > j) == pending) for j in r] for i in a]
        bonus = total + 1
        reward = [[bonus + s if ok else 0 for s, ok in zip(row, valid)]
                  for row, valid in zip(score, allowed)]
        plan, u, v = transportation(supply, demand, reward)
        if ([sum(row) for row in plan] != supply or
                [sum(col) for col in zip(*plan)] != demand or
                any(type(x) is not int or x < 0 for row in plan for x in row)):
            raise ArithmeticError("invalid transport plan")
        value = 0
        for i, row in enumerate(plan):
            for j, x in enumerate(row):
                if not allowed[i][j]:
                    if x:
                        raise ValueError("marginals require a positive-position tie")
                    continue
                if u[i] + v[j] - bonus < score[i][j]:
                    raise ArithmeticError("invalid dual bound")
                value += x * score[i][j]
        dual = sum(x*(y-bonus) for x, y in zip(supply, u)) + sum(
            x*y for x, y in zip(demand, v))
        if value != dual:
            raise ArithmeticError("transport bound unattained")
        return Fraction(value, total)

    return 1 - maximum(False), maximum(True)


def probability(value):
    if type(value) not in (int, str):
        raise ValueError("use an integer or an exact probability string")
    try:
        result = Fraction(value)
    except ZeroDivisionError as exc:
        raise ValueError("probability has zero denominator") from exc
    if not 0 <= result <= 1:
        raise ValueError("probability outside [0,1]")
    return result


def arm_interval(arm):
    if 'pending_interval' not in arm:
        return occupancy_interval(**arm)
    if set(arm) != {'pending_interval'}:
        raise ValueError("supply either a pending interval or position marginals")
    if not isinstance(arm['pending_interval'], (list, tuple)):
        raise ValueError("pending interval needs two endpoints")
    lo, hi = map(probability, arm['pending_interval'])
    if lo > hi:
        raise ValueError("reversed pending interval")
    return lo, hi


def compare(left, right, continuation_gaps=None, reach_lower=None):
    lo, hi = arm_interval(left)
    low, high = arm_interval(right)
    result = {'left': [str(lo), str(hi)], 'right': [str(low), str(high)],
              'occupancy_advantage_upper': str(max(hi-low, high-lo))}
    if reach_lower is not None and continuation_gaps is None:
        raise ValueError("reach evidence requires continuation_gaps (possibly empty)")
    if continuation_gaps is not None:
        if not isinstance(continuation_gaps, dict) or set(continuation_gaps) - {'empty', 'pending'}:
            raise ValueError("conditional gap names must be empty or pending")
        empty = probability(continuation_gaps.get('empty', 1))
        pending = probability(continuation_gaps.get('pending', 1))

        def directed(p, q):
            return p - q + (1-p)*empty + q*pending

        result['continuation_advantage_upper'] = str(max(directed(hi, low), directed(high, lo)))
        if reach_lower is not None:
            if not isinstance(reach_lower, dict) or set(reach_lower) != {'left', 'right'}:
                raise ValueError("supply a reach lower bound for each arm")
            a = probability(reach_lower['left'])
            b = probability(reach_lower['right'])

            def retained(p, q):
                common_empty = min(a*(1-p), b*(1-q))
                common_pending = min(a*p, b*q)
                return common_empty*(1-empty) + common_pending*(1-pending)

            # Each minimum of affine masses is concave in (p,q).
            credit = min(retained(p, q) for p in (lo, hi) for q in (low, high))
            result['stopped_advantage_upper'] = str(1-credit)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('marginals', type=Path)
    args = cli.parse_args()
    try:
        print(json.dumps(compare(**json.loads(args.marginals.read_text()))))
    except (OSError, ValueError, TypeError) as exc:
        cli.exit(1, str(exc) + '\n')
