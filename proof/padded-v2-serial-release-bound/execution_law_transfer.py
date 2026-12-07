"""Price a qualified transfer from the audited model to original executions."""
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
HEADROOM = runpy.run_path(str(HERE / "weighted_headroom.py"))
PROBABILITY = HEADROOM["PROBABILITY"]
ARMS = ("real", "ideal")


def mismatch_upper(arm, fuel):
    if type(arm) is not dict or arm.keys() != {"initial_mismatch_upper", "round_mismatch_uppers"}:
        raise ValueError("expected initial and ordered round mismatch bounds for one arm")
    rounds = arm["round_mismatch_uppers"]
    if type(rounds) is not list or len(rounds) != fuel:
        raise ValueError("round mismatch bounds must match the exact original fuel")
    # Each bound is conditional on the hypothesized matching prefix. The
    # product lower-bounds survival through those prefixes.
    survival = 1 - PROBABILITY(arm["initial_mismatch_upper"], "initial execution mismatch")
    for value in rounds:
        survival *= 1 - PROBABILITY(value, "conditional round execution mismatch")
    return 1 - survival


def compute(by_tape, audited_per_tape, fuel, target, tapes):
    """Apply qualified mismatch bounds on both arms at each original tape."""
    if type(fuel) is not int or fuel < 0:
        raise ValueError("expected nonnegative original fuel")
    target = PROBABILITY(target, "execution-law target")
    weights = HEADROOM["aggregate_weights"](tapes)
    if (type(by_tape) is not dict or by_tape.keys() != weights.keys()
            or type(audited_per_tape) is not dict or audited_per_tape.keys() != weights.keys()):
        raise ValueError("execution-law claims and audited bounds must cover the exact original positive tape support")

    per_tape, clipped = {}, {}
    for tape in weights:
        descriptor = by_tape[tape]
        if type(descriptor) is not dict or descriptor.keys() != set(ARMS):
            raise ValueError("expected separate real and ideal execution-law claims")
        audited = audited_per_tape[tape]
        if type(audited) is not dict or "clipped_gap_upper" not in audited:
            raise ValueError("an original tape lacks its audited clipped model gap")
        modeled = PROBABILITY(audited["clipped_gap_upper"], "audited clipped model gap")
        mismatch = {arm: mismatch_upper(descriptor[arm], fuel) for arm in ARMS}
        raw = modeled + sum(mismatch.values())
        clipped[tape] = min(raw, Fraction(1))
        per_tape[tape] = {
            "modeled_clipped_gap_upper": str(modeled),
            "mismatch_upper_by_arm": {arm: str(value) for arm, value in mismatch.items()},
            "raw_gap_upper": str(raw),
            "clipped_gap_upper": str(clipped[tape]),
        }

    mass = sum(weights.values())
    weighted = sum(weights[tape] * clipped[tape] for tape in weights) / mass
    maximum = max(clipped.values())
    return {
        "status": "conditional_on_qualified_execution_law_transfer",
        "scope": "all_lawful_policies_on_original_positive_tape_support",
        "fuel": fuel,
        "target": str(target),
        "original_tape_mass": mass,
        "per_tape": per_tape,
        "original_weighted_gap_upper": str(weighted),
        "maximum_per_tape_gap_upper": str(maximum),
        "fits_original_weighted_target_conditionally": weighted <= target,
        "fits_maximum_target_conditionally": maximum <= target,
    }
