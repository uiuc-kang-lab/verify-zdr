"""Exact probability gaps for tests of response reads on two finite Qwen replay laws."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
HISTORICAL = (
    "native-client-session", "native-client-repeat", "native-write-dispatch-1",
    "native-write-dispatch-2", "native-stdout-session", "native-completion-session",
    "rebuild-2026-12-03/session",
)


def variation(left, right):
    a, b = Counter(left), Counter(right)
    return sum(abs(Fraction(a[k], len(left)) - Fraction(b[k], len(right))) for k in a.keys() | b.keys()) / 2


def deadline_gaps(historical, pilot):
    # The deadline scores already completed runs; it does not alter their schedules.
    clock = "request_send_to_header_return_ns"
    deadlines = sorted({0, *(row[clock] for row in historical + pilot)})
    best = {}
    for deadline in deadlines:
        def project(rows):
            return [(tuple(row["body_returns"]), row[clock] <= deadline) for row in rows]

        left, right = project(historical), project(pilot)
        for name, gap in (("deadline_bit", variation([b for _, b in left], [b for _, b in right])),
                          ("deadline_bit_and_body_pattern", variation(left, right))):
            if name not in best or gap > best[name][0]:
                best[name] = (gap, deadline)
    return {name: {"maximum_gap": str(gap), "witness_deadline_ns": deadline}
            for name, (gap, deadline) in best.items()}


def compare():
    measure = runpy.run_path(str(HERE / "check.py"))["measure"]
    historical = [measure(HERE.parent / folder) for folder in HISTORICAL]
    pilot = json.loads((HERE / "evidence.json").read_bytes())
    if [row["trial"] for row in pilot] != [1, 2, 3, 4] or any(row["outcome"] != "completed" for row in pilot):
        raise ValueError("comparison requires the four original completed pilot trials")
    left, right = [[tuple(row["body_returns"]) for row in rows] for rows in (historical, pilot)]
    split = lambda patterns: [len(pattern) > 1 for pattern in patterns]
    return {"historical_split": str(Fraction(sum(split(left)), len(left))),
            "pilot_split": str(Fraction(sum(split(right)), len(right))),
            "any_split_bit_test": str(variation(split(left), split(right))),
            "any_body_read_pattern_test": str(variation(left, right)),
            "passive_deadlines": deadline_gaps(historical, pilot)}


if __name__ == "__main__":
    print(json.dumps(compare(), indent=2))
