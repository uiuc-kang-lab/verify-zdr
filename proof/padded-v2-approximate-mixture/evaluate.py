"""Evaluate a public two-component reply law on one supplied finite family."""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re


def fields(value, expected):
    if not isinstance(value, dict) or value.keys() != set(expected):
        raise ValueError(f"expected fields {', '.join(expected)}")


def digest(value):
    if not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError("expected a lowercase SHA-256 digest")
    return value


def population(rows):
    if not isinstance(rows, list):
        raise ValueError("expected an ordered list of weighted joint outcomes")
    counts = Counter()
    for row in rows:
        fields(row, ("joint_outcome_sha256", "weight"))
        weight = row["weight"]
        if type(weight) is not int or weight < 0:
            raise ValueError("expected a nonnegative integer weight")
        counts[digest(row["joint_outcome_sha256"])] += weight
    return counts


def normalized(counts):
    mass = sum(counts.values())
    if not mass:
        raise ValueError("expected a positive population")
    return {key: Fraction(weight, mass) for key, weight in counts.items() if weight}


def distance(left, right):
    # On normalized laws the event selecting the positive excess attains this gap.
    return sum((max(0, weight - right.get(k, 0)) for k, weight in left.items()), Fraction())


def calibrate(low, high, fast_error, slow_error):
    a, b = 1 - fast_error, 1 - slow_error
    # When both components have unit error every choice has the same ceiling.
    mix = (a * low + b * high) / (a + b) if a + b else (low + high) / 2

    def ceiling(p):
        return abs(p - mix) + min(p, mix) * fast_error + min(1 - p, 1 - mix) * slow_error

    return mix, max(ceiling(low), ceiling(high))


def evaluate(document):
    fields(document, ("format", "public_scope_sha256", "public_components", "original_cases"))
    if document["format"] != "fv-zdr/v2-finite-component-comparison/v1":
        raise ValueError("unexpected component comparison format")
    scope = digest(document["public_scope_sha256"])
    components = document["public_components"]
    fields(components, ("fast", "slow"))
    public = [normalized(population(components[side])) for side in ("fast", "slow")]
    cases = document["original_cases"]
    if not isinstance(cases, list) or not cases:
        raise ValueError("expected a nonempty original hidden-case family")
    fast_fractions = []
    actual_laws = []
    errors = [Fraction(), Fraction()]
    for case in cases:
        fields(case, ("fast", "slow"))
        arms = [population(case[side]) for side in ("fast", "slow")]
        total = arms[0] + arms[1]
        actual_laws.append(normalized(total))
        fast_fractions.append(Fraction(sum(arms[0].values()), sum(total.values())))
        for i, arm in enumerate(arms):
            if sum(arm.values()):
                errors[i] = max(errors[i], distance(normalized(arm), public[i]))

    low, high = min(fast_fractions), max(fast_fractions)
    mix, cap = calibrate(low, high, *errors)
    ideal = {key: mix * public[0].get(key, 0) + (1 - mix) * public[1].get(key, 0)
             for key in public[0].keys() | public[1].keys()}
    exact = max(distance(law, ideal) for law in actual_laws)
    if exact > cap:
        raise ValueError("component certificate understates the exact finite joint-law gap")
    return {"public_scope_sha256": scope, "original_cases": len(cases), "fast_range": [str(low), str(high)],
            "component_distance_upper": {"fast": str(errors[0]), "slow": str(errors[1])},
            "public_fast_probability": str(mix), "uniform_component_ceiling": str(cap),
            "maximum_exact_joint_gap_for_selected_mixture": str(exact),
            "qualification": "conditional_on_complete_original_family_joint_outcomes_and_public_provisioning"}


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON field")
        result[key] = value
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", type=Path)
    args = parser.parse_args()
    try:
        raw = args.family.read_bytes()
        report = evaluate(json.loads(raw, object_pairs_hook=unique))
        report["input_sha256"] = hashlib.sha256(raw).hexdigest()
        print(json.dumps(report, indent=2))
    except (ValueError, OSError) as error:
        parser.exit(1, str(error) + "\n")
