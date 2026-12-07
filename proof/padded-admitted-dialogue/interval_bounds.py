"""Bound fixed-trace first-positive deadline tests using original weighted intervals."""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path


def natural(value):
    return type(value) is int and value >= 0


def deadline_bounds(arms, allow_stop=False):
    if not isinstance(arms, dict) or arms.keys() != {"real", "ideal"}:
        raise ValueError("expected real and ideal populations")
    masses = []
    # Each endpoint increments the possible and/or definite cumulative counts.
    changes = defaultdict(lambda: defaultdict(lambda: [0, 0, 0, 0]))
    for side, name in enumerate(("real", "ideal")):
        mass = 0
        for row in arms[name]:
            if not isinstance(row, dict) or row.keys() != {"view", "weight", "earliest", "latest"}:
                raise ValueError("expected view, weight, earliest and latest")
            view, weight = row["view"], row["weight"]
            lo, hi = row["earliest"], row["latest"]
            if not isinstance(view, str) or not natural(weight):
                raise ValueError("invalid public view or original weight")
            if lo is not None and not natural(lo):
                raise ValueError("invalid earliest positive time")
            if hi is not None and (not natural(hi) or lo is None or hi < lo):
                raise ValueError("invalid latest positive time")
            mass += weight
            events = changes[view]
            if lo is not None:
                events[lo][2 * side] += weight
            if hi is not None:
                events[hi][2 * side + 1] += weight
        if not mass:
            raise ValueError("each original arm needs positive mass")
        masses.append(mass)

    real, ideal = masses
    sums = [0] * 4
    lower_rules = [{}, {}]
    for view, endpoints in changes.items():
        counts = [0] * 4
        best = [0] * 4 if allow_stop else None
        deadlines = [None, None]
        for t in sorted(endpoints.keys() | {0}):
            counts = [a + b for a, b in zip(counts, endpoints[t])]
            rp, rd, ip, id_ = counts
            scores = [rp * ideal - id_ * real, ip * real - rd * ideal,
                      rd * ideal - ip * real, id_ * real - rp * ideal]
            for direction in range(2):
                index = direction + 2
                if best is None or scores[index] > best[index]:
                    deadlines[direction] = t
            best = scores if best is None else list(map(max, best, scores))
        sums = [a + b for a, b in zip(sums, best)]
        for rule, t in zip(lower_rules, deadlines):
            rule[view] = t
    denominator = real * ideal
    direction = int(sums[3] > sums[2])
    return {"guaranteed_lower": str(Fraction(max(0, *sums[2:]), denominator)),
            "possible_upper": str(Fraction(max(sums[:2]), denominator)),
            "lower_witness": {"orientation": ("real_minus_ideal", "ideal_minus_real")[direction],
                              "deadlines": lower_rules[direction]} if sums[direction + 2] > 0 else None}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("population", type=Path)
    parser.add_argument("--allow-stop", action="store_true")
    args = parser.parse_args()
    print(json.dumps(deadline_bounds(json.loads(args.population.read_bytes()), args.allow_stop)))
