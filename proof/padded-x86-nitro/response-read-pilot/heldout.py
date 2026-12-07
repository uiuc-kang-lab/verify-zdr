"""Compare a frozen public timing simulator with an independent eight-slot capture."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from prospective import HERE, native, verified_trials


def simulate(training, word):
    """Emit one public projection from a uniform 27-bit private tape."""
    if type(word) is not int or not 0 <= word < (1 << 27):
        raise ValueError("expected a 27-bit tape")
    row = training[word >> 24]
    jitter = (word & ((1 << 24) - 1)) - (1 << 23)
    return tuple(row["body_returns"]), row["header_delay_ns"] + jitter


def empirical_points(rows):
    law = []
    for row in rows:
        if row["outcome"] != "completed":
            law.append((None, 0, 0))
            continue
        delay = row["header_delay_ns"]
        law.append((tuple(row["body_returns"]), delay, delay))
    return law


def projected(law, deadline):
    counts = Counter()
    for pattern, lo, hi in law:
        if pattern is None:
            counts[None] += Fraction(1, len(law))
            continue
        width = hi - lo + 1
        early = min(width, max(0, deadline - lo + 1))
        counts[pattern, True] += Fraction(early, width * len(law))
        counts[pattern, False] += Fraction(width - early, width * len(law))
    return counts


def distance(left, right):
    return sum(abs(left[k] - right[k]) for k in left.keys() | right.keys()) / 2


def compare(real, simulator):
    # Each bin mass is affine between adjacent knots. Total variation is
    # convex there, so its maximum occurs at one of the two endpoints.
    deadlines = {0}
    for pattern, lo, hi in real + simulator:
        if pattern is not None:
            deadlines.update((max(0, lo - 1), hi))
    best = Fraction(-1)
    for deadline in sorted(deadlines):
        left, right = projected(real, deadline), projected(simulator, deadline)
        gap = distance(left, right)
        if gap > best:
            best, witness = gap, deadline
            accepting = [k for k in left if left[k] > right[k]]
            positive = {arm: str(sum(hist[k] for k in accepting))
                        for arm, hist in (("hardware", left), ("simulator", right))}
            outcomes = [None if k is None else {"pattern": list(k[0]), "by_deadline": k[1]} for k in accepting]

    # A discrete empirical law contributes overlap only on its actual atoms.
    atoms = Counter()
    for pattern, lo, hi in real:
        if lo != hi:
            raise ValueError("expected empirical point observations")
        atoms[pattern, lo] += Fraction(1, len(real))
    overlap = 0
    for (pattern, t), mass in atoms.items():
        simulated = sum(Fraction(1, len(simulator) * (hi - lo + 1))
                        for p, lo, hi in simulator if p == pattern and lo <= t <= hi)
        overlap += min(mass, simulated)
    return {"worst_deadline_gap": str(best), "witness_deadline_ns": witness,
            "accepting_outcomes": outcomes, "witness_probabilities": positive,
            "exact_time_gap": str(1 - overlap)}


def score(client, verifier, captures):
    archive = HERE / "prospective-evidence.json"
    if native.sha(archive) != "fefc3cd882a37d23ead45ef084363e05e832b5039fab9c4373ae87e0d0df440e":
        raise ValueError("different calibration rows")
    reference = HERE / "bracket-evidence.json"
    if native.sha(reference) != "701e419d9d5219ba2f8fa333cbe486c8abd2ce69635e72102e52ebce313e42e4":
        raise ValueError("different two-delay simulator")
    training = json.loads(archive.read_bytes())["trials"]
    legacy = json.loads(reference.read_bytes())
    if len(training) != 8 or any(r["outcome"] != "completed" for r in training):
        raise ValueError("expected eight completed calibration rows")
    trials = verified_trials(client, verifier, captures)
    if {r.get("public_capture_sha256") for r in training} & {r.get("public_capture_sha256") for r in trials}:
        raise ValueError("reused calibration capture")
    real = empirical_points(trials)
    smoothed = []
    for i in range(8):
        pattern, lo = simulate(training, i << 24)
        _, hi = simulate(training, ((i + 1) << 24) - 1)
        smoothed.append((pattern, lo, hi))
    return {"plan_commit": "511fc440", "trials": [{k: v for k, v in r.items() if k != "event"} for r in trials],
            "smoothed": compare(real, smoothed),
            "two_delay": compare(real, [(tuple(legacy["pattern"]), t, t) for t in legacy["delays_ns"]])}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "verifier", "captures"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    print(json.dumps(score(args.client.resolve(), args.verifier.resolve(), args.captures.resolve()), indent=2))
