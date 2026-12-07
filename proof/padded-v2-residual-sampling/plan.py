"""Plan a single all-pass test of the original finite charge budget."""

import argparse
from fractions import Fraction
import json
from math import comb
import re


EXACT_COMPARISON_FACTORS = 64
FRACTION_REPORT_BITS = 12000
SEGMENT_COUNTS = (1, 4, 16, 64, 256)


def probability(value, name):
    if type(value) is int or isinstance(value, Fraction):
        result = Fraction(value)
    elif isinstance(value, str) and re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", value):
        result = Fraction(value)
    else:
        raise ValueError(f"{name} must be an exact rational")
    if not 0 <= result <= 1:
        raise ValueError(f"{name} must be between zero and one")
    return result


def all_pass_counts(unresolved, bad, draws):
    """Return a numerator and denominator for missing every bad residual unit."""
    if draws > unresolved - bad:
        return 0, 1
    if draws <= bad:
        return comb(unresolved - bad, draws), comb(unresolved, draws)
    # The missed bad units must all lie in the complement of the sample.
    return comb(unresolved - draws, bad), comb(unresolved, bad)


def fixed_power(base, exponent, scale, *, upward):
    """Bound a power of a fixed-point value using directed integer rounding."""
    result = scale
    adjustment = scale - 1 if upward else 0
    while exponent:
        if exponent & 1:
            result = (result * base + adjustment) // scale
        exponent >>= 1
        if exponent:
            base = (base * base + adjustment) // scale
    return result


def all_pass_bounds(unresolved, removed, factors, scale, segments):
    """Enclose the scaled product by the first and last factor in each block."""
    lower, upper = scale, scale
    for j in range(segments):
        first = j * factors // segments
        end = (j + 1) * factors // segments
        last = end - 1
        size = end - first
        last_denominator = unresolved - last
        first_denominator = unresolved - first
        last_floor = (last_denominator - removed) * scale // last_denominator
        first_ceil = ((first_denominator - removed) * scale + first_denominator - 1) // first_denominator
        lo = fixed_power(last_floor, size, scale, upward=False)
        hi = fixed_power(first_ceil, size, scale, upward=True)
        lower = lower * lo // scale
        upper = (upper * hi + scale - 1) // scale
    return lower, upper


def meets_risk(unresolved, bad, draws, risk):
    if draws > unresolved - bad:
        return True
    factors, removed = sorted((bad, draws))
    if factors > EXACT_COMPARISON_FACTORS:
        # Keep rounding error small relative to the risk and the factor count.
        precision = 96 + factors.bit_length() + risk.denominator.bit_length() - risk.numerator.bit_length()
        scale = 1 << precision
        threshold = risk.numerator * scale
        for segments in SEGMENT_COUNTS:
            lower, upper = all_pass_bounds(unresolved, removed, factors, scale, min(segments, factors))
            if upper * risk.denominator <= threshold:
                return True
            if lower * risk.denominator > threshold:
                return False

    # An interval straddling the exact threshold cannot justify either result.
    favorable, total = all_pass_counts(unresolved, bad, draws)
    return favorable * risk.denominator <= total * risk.numerator


def probability_report(unresolved, bad, draws):
    if draws > unresolved - bad:
        return "0"
    factors, removed = sorted((bad, draws))
    # C(u,k) <= u**k. Avoid building or stringifying very large integers.
    if factors * unresolved.bit_length() <= FRACTION_REPORT_BITS:
        return str(Fraction(*all_pass_counts(unresolved, bad, draws)))
    return {"format": "binomial_ratio", "numerator": [unresolved - removed, factors],
            "denominator": [unresolved, factors]}


def minimum_draws(unresolved, bad, risk):
    """Find the first draw count with an all-pass probability at most risk."""
    if risk == 1:
        return 0
    last = unresolved - bad + 1
    if risk == 0:
        return last

    low, high = 0, 1
    while not meets_risk(unresolved, bad, high, risk):
        low, high = high, min(last, 2 * high)
    while high - low > 1:
        middle = (low + high) // 2
        if meets_risk(unresolved, bad, middle, risk):
            high = middle
        else:
            low = middle
    return high


def plan(population, certified_good, certified_bad, charge_budget, false_approval_risk):
    """Plan uniform draws from the unresolved units of a fixed original population."""
    counts = (population, certified_good, certified_bad)
    if any(type(count) is not int or count < 0 for count in counts) or population == 0:
        raise ValueError("population must be positive and certified counts must be nonnegative integers")
    if certified_good + certified_bad > population:
        raise ValueError("disjoint certified counts exceed the original population")
    budget = probability(charge_budget, "charge budget")
    risk = probability(false_approval_risk, "false approval risk")
    unresolved = population - certified_good - certified_bad
    limit = population * budget.numerator // budget.denominator
    result = {
        "population": population,
        "certified_good": certified_good,
        "certified_bad": certified_bad,
        "unresolved": unresolved,
        "charge_budget": str(budget),
        "false_approval_risk": str(risk),
        "maximum_allowed_bad": limit,
    }
    if certified_bad > limit:
        return {**result, "status": "budget_violated"}
    if certified_bad + unresolved <= limit:
        return {**result, "status": "budget_proven"}

    bad = limit - certified_bad + 1
    draws = minimum_draws(unresolved, bad, risk)
    return {
        **result,
        "status": "sample_residual",
        "minimum_over_budget_residual_bad": bad,
        "draws": draws,
        "false_approval_upper": probability_report(unresolved, bad, draws),
        "previous_false_approval_upper": probability_report(unresolved, bad, draws - 1) if draws else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--population", required=True, type=int)
    parser.add_argument("--certified-good", required=True, type=int)
    parser.add_argument("--certified-bad", required=True, type=int)
    parser.add_argument("--charge-budget", required=True)
    parser.add_argument("--false-approval-risk", required=True)
    args = parser.parse_args()
    try:
        result = plan(**vars(args))
        print(json.dumps(result, indent=2, sort_keys=True))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
