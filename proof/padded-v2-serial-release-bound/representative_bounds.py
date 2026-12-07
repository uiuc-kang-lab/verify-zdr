"""Compose real vote evidence and simulator coverage on the original host law."""
from fractions import Fraction


UNIT = (Fraction(0), Fraction(1))
SIGNED = (Fraction(-1), Fraction(1))


def interval(report):
    return Fraction(report["lower"]), Fraction(report["upper"])


def report(bounds):
    low, high = bounds
    return {"lower": str(low), "upper": str(high)}


def intersect(*bounds):
    low = max(pair[0] for pair in bounds)
    high = min(pair[1] for pair in bounds)
    if low > high:
        raise ValueError("representative observations contradict the selected bounds")
    return low, high


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def expand(bounds, cost):
    return bounds[0] - cost, bounds[1] + cost


def compose(target, reference, reference_gap, reference_simulator, sim_change, real_cap=None):
    """All differences use target minus reference or real minus simulator."""
    real_change = subtract(target, reference)
    if real_cap is not None:
        real_change = intersect(real_change, (-real_cap, real_cap))
    old_sim = intersect(UNIT, reference_simulator, subtract(reference, reference_gap))
    new_sim = intersect(UNIT, expand(old_sim, sim_change))
    via_change = expand((reference_gap[0] + real_change[0], reference_gap[1] + real_change[1]), sim_change)
    return intersect(SIGNED, subtract(target, new_sim), via_change)


def average(ranges, weights):
    total = sum(weights.values())
    return tuple(sum(w * ranges[t][k] for t, w in weights.items()) / total for k in (0, 1))


def evaluate(checked, original_gap, audit, simulator_rows, weights):
    """Tighten the result both before and after averaging over host tapes."""
    reference_sims, completed = {}, {}
    for tape in weights:
        old = checked["per_tape"][tape]
        old_cap = Fraction(old["gap_upper"])
        gap = interval(old["real_minus_installed"]) if "real_minus_installed" in old else (-old_cap, old_cap)
        direct_sim = UNIT
        if "middle_vote_audit" in old:
            alt = interval(old["middle_vote_audit"]["by_arm"]["alternate"])
            direct_sim = intersect(UNIT, expand(alt, Fraction(old["installed_response_upper"])))
        arms = audit["by_host_tape"][tape]["by_arm"]
        ref, target = interval(arms["reference_real"]), interval(arms["target_real"])
        reference_sims[tape] = intersect(direct_sim, subtract(ref, gap))
        change = Fraction(simulator_rows[tape]["unresolved_simulator_gap_upper"])
        completed[tape] = compose(target, ref, gap, direct_sim, change)

    change = sum(weights[t] * Fraction(simulator_rows[t]["unresolved_simulator_gap_upper"])
                 for t in weights) / sum(weights.values())
    cap = Fraction(audit["reviewed_real_gap_upper"]) if "reviewed_real_gap_upper" in audit else None
    global_bound = compose(interval(audit["by_arm"]["target_real"]), interval(audit["by_arm"]["reference_real"]),
                           original_gap, average(reference_sims, weights), change, cap)
    local_bound = average(completed, weights)
    return intersect(global_bound, local_bound), {
        "reference_simulator_rates": {t: report(v) for t, v in reference_sims.items()},
        "by_host_tape": {t: report(v) for t, v in completed.items()},
        "weighted_host_interval": report(local_bound),
        "whole_host_interval": report(global_bound),
    }
