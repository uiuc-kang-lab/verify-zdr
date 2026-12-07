"""Mix checked environment intervals under one installed response rule."""

from collections.abc import Iterable, Mapping, Set
from fractions import Fraction
import re


CHECKED_SCOPE = "selected_policy_test_environment_and_installed_response_rule"
CHECKED_STATUS = "conditional_on_original_laws_and_endpoints"


def pin(value, label):
    if type(value) is not str or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError(f"expected a lowercase SHA-256 for {label}")


def rational(value, label):
    if type(value) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value):
        return Fraction(value)
    if type(value) in (int, Fraction):
        return Fraction(value)
    raise ValueError(f"expected an exact rational for {label}")


def probability(value, label):
    result = rational(value, label)
    if not 0 <= result <= 1:
        raise ValueError(f"expected a probability for {label}")
    return result


def ordered_private_tapes(tapes):
    if not isinstance(tapes, Iterable) or isinstance(tapes, (str, bytes, Mapping, Set)):
        raise ValueError("expected an ordered original private tape law")
    original, positive = [], {}
    for entry in tapes:
        if type(entry) not in (tuple, list) or len(entry) != 2:
            raise ValueError("expected an original private tape identity and weight")
        tape, weight = entry
        pin(tape, "original private tape")
        if type(weight) is not int or weight < 0:
            raise ValueError("original private tape weight must be a nonnegative integer")
        original.append({"private_tape_sha256": tape, "weight": weight})
        if weight:
            positive[tape] = positive.get(tape, 0) + weight
    if not positive:
        raise ValueError("original private tape law must have positive total weight")
    return original, positive


def component(report, installation, limit, environment):
    if report is None:
        return "unqualified_private_tape", Fraction(-1), Fraction(1)
    if (not isinstance(report, Mapping) or report.get("scope") != CHECKED_SCOPE
            or report.get("status") != CHECKED_STATUS):
        raise ValueError("expected a checked installed response application report")
    if (report.get("installation_sha256") != installation or "limit" not in report
            or type(report["limit"]) is not type(limit) or report["limit"] != limit):
        raise ValueError("component report changes the original installed rule")
    if report.get("environment_sha256") != environment:
        raise ValueError("component report changes the selected environment")
    cap = probability(report.get("original_weighted_gap_upper"), "host-weighted component vote gap")
    if "original_weighted_real_minus_installed" not in report:
        return "symmetric_gap_upper", -cap, cap
    interval = report["original_weighted_real_minus_installed"]
    if not isinstance(interval, Mapping) or interval.keys() != {"lower", "upper"}:
        raise ValueError("expected exact lower and upper component endpoints")
    low, high = (rational(interval[key], "component vote difference") for key in ("lower", "upper"))
    if not -1 <= low <= high <= 1:
        raise ValueError("invalid component vote difference interval")
    if cap != max(-low, high):
        raise ValueError("component interval and absolute gap are inconsistent")
    return "signed_interval", low, high


def endpoints(low, high):
    return {"lower": str(low), "upper": str(high)}


def aggregate(tapes, reports, *, installation_sha256, limit, environment_by_tape, target):
    """Price one original private tape law over fixed deterministic environments."""
    pin(installation_sha256, "installed response rule")
    if limit is not None and (type(limit) is not int or not 0 <= limit < 1 << 64):
        raise ValueError("installed response limit must be null or a u64")
    goal = probability(target, "mixture target")
    original, weights = ordered_private_tapes(tapes)
    for supplied in (reports, environment_by_tape):
        if not isinstance(supplied, Mapping) or supplied.keys() != weights.keys():
            raise ValueError("mixture input must cover exactly the original positive private tapes")

    per_tape = {}
    sum_low = sum_high = maximum = Fraction()
    mass = sum(weights.values())
    for tape, weight in weights.items():
        environment = environment_by_tape[tape]
        pin(environment, "selected original environment")
        basis, low, high = component(reports[tape], installation_sha256, limit, environment)
        cap = max(-low, high)
        per_tape[tape] = {"environment_sha256": environment, "original_weight": weight, "basis": basis,
                          "real_minus_installed": endpoints(low, high), "gap_upper": str(cap)}
        sum_low += weight * low
        sum_high += weight * high
        maximum = max(maximum, cap)
    low, high = sum_low / mass, sum_high / mass
    weighted = max(-low, high)
    return {
        "scope": "fixed_private_tape_conditioned_environment_assignment",
        "status": "conditional_on_checked_original_components_and_common_private_tape_law",
        "installation_sha256": installation_sha256,
        "limit": limit,
        "original_private_tapes": original,
        "original_private_tape_mass": mass,
        "per_private_tape": per_tape,
        "private_weighted_real_minus_installed": endpoints(low, high),
        "original_private_weighted_gap_upper": str(weighted),
        "maximum_private_component_gap_upper": str(maximum),
        "target": str(goal),
        "fits_original_private_weighted_target_conditionally": weighted <= goal,
        "fits_maximum_private_component_target_conditionally": maximum <= goal,
    }
