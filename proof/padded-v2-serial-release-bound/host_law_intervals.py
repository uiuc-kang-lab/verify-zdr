"""Optimize the audited gap over qualified intervals for one common host law."""
from fractions import Fraction
import re


def probability(value, field):
    if type(value) is int or isinstance(value, Fraction):
        parsed = Fraction(value)
    elif isinstance(value, str) and re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", value):
        parsed = Fraction(value)
    else:
        raise ValueError(f"expected an exact probability for {field}")
    if not 0 <= parsed <= 1:
        raise ValueError(f"expected an exact probability for {field}")
    return parsed


def bounds(value, field):
    if type(value) is not dict or value.keys() != {"lower", "upper"}:
        raise ValueError(f"expected exact lower and upper bounds for {field}")
    lower = probability(value["lower"], f"{field} lower bound")
    upper = probability(value["upper"], f"{field} upper bound")
    if lower > upper:
        raise ValueError(f"reversed host law interval for {field}")
    return lower, upper


def _constraints(intervals, positive_support):
    if type(intervals) is not dict or intervals.keys() != {"by_tape", "other"}:
        raise ValueError("expected named host-law intervals and one other interval")
    support = tuple(positive_support)
    by_tape = intervals["by_tape"]
    if (not support or any(type(tape) is not str or not tape for tape in support)
            or len(support) != len(set(support))
            or type(by_tape) is not dict or by_tape.keys() != set(support)):
        raise ValueError("host-law intervals must cover the exact original positive tape support")

    selected = {tape: bounds(by_tape[tape], f"original tape {tape}") for tape in support}
    other_lower, other_upper = bounds(intervals["other"], "other host tapes")
    lower_mass = other_lower + sum(lower for lower, _ in selected.values())
    upper_mass = other_upper + sum(upper for _, upper in selected.values())
    if not lower_mass <= 1 <= upper_mass:
        raise ValueError("host-law intervals admit no normalized common law")
    return selected, other_lower, other_upper, lower_mass


def _maximum(constraints, caps):
    selected, other_lower, other_upper, lower_mass = constraints
    if type(caps) is not dict or caps.keys() != selected.keys():
        raise ValueError("audited caps must cover the exact original positive tape support")
    caps = {tape: probability(cap, "audited clipped gap") for tape, cap in caps.items()}

    remaining = 1 - lower_mass
    threshold = Fraction(1)
    # Other tapes carry the full gap, so they can take available mass first.
    extra = min(remaining, other_upper - other_lower)
    other = other_lower + extra
    remaining -= extra
    law = {tape: lower for tape, (lower, _) in selected.items()}
    for tape in sorted(caps, key=lambda key: (-caps[key], key)):
        extra = min(remaining, selected[tape][1] - law[tape])
        law[tape] += extra
        remaining -= extra
        if extra:
            threshold = caps[tape]
        if not remaining:
            break

    worst = other + sum(law[tape] * cap for tape, cap in caps.items())
    # Every feasible law has total mass one. Shift each coefficient by
    # threshold and maximize each resulting signed term at its own bound.
    dual = threshold + (1 - threshold) * other_upper
    for tape, cap in caps.items():
        lower, upper = selected[tape]
        dual += (cap - threshold) * (upper if cap >= threshold else lower)
    if remaining or other + sum(law.values()) != 1 or worst != dual:
        raise ValueError("host-law allocation and threshold certificate disagree")

    return worst, law, other, threshold, dual


def prepare(intervals, positive_support):
    """Validate interval inputs once and return an exact upper-bound evaluator."""
    constraints = _constraints(intervals, positive_support)

    def upper(caps):
        return _maximum(constraints, caps)[0]

    return upper


def evaluate(intervals, per_tape, target):
    """Return the maximum assessed upper bound and a feasible maximizing common law."""
    target = probability(target, "host-law target")
    if type(per_tape) is not dict:
        raise ValueError("expected audited gaps on the original positive tape support")
    constraints = _constraints(intervals, per_tape)
    caps = {}
    for tape, row in per_tape.items():
        if type(row) is not dict or "clipped_gap_upper" not in row:
            raise ValueError("an original tape lacks its audited clipped gap")
        caps[tape] = row["clipped_gap_upper"]
    worst, law, other, threshold, dual = _maximum(constraints, caps)
    return {
        "status": "conditional_on_qualified_common_host_law_intervals",
        "scope": "all_lawful_policies_with_one_common_host_law",
        "target": str(target),
        "worst_gap_upper": str(worst),
        "dual_threshold": str(threshold),
        "dual_gap_upper": str(dual),
        "fits_target_conditionally": worst <= target,
        "other_gap_upper": "1",
        "maximizing_common_host_law": {"by_tape": {tape: str(weight) for tape, weight in law.items()},
                                      "other": str(other)},
    }
