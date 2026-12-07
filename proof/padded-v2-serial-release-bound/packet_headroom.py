"""Plan a hypothetical per-tape packet budget from the audited exterior."""
from fractions import Fraction
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
SAMPLING = runpy.run_path(str(HERE.parent / "padded-v2-residual-sampling/plan.py"))
QUALIFICATION = "hypothetical_replan_requires_new_signed_precommitment_and_original_qualification"


def nonnegative(value, field):
    if type(value) is int or isinstance(value, Fraction):
        result = Fraction(value)
    elif isinstance(value, str) and re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", value):
        result = Fraction(value)
    else:
        raise ValueError(f"{field} must be an exact nonnegative rational")
    if result < 0:
        raise ValueError(f"{field} must be an exact nonnegative rational")
    return result


def plan(tape_plan, audited_tape, target, risk):
    """Find the largest integer packet budget fitting the maximum-per-tape target.

    The nominal headroom is target minus the audited fixed losses. The actual
    frontier also uses clipping at one and the existing packet bound. A
    replacement campaign takes only the census counts from the current plan.
    The result concerns the assessed envelope and certified census. Any
    proposed campaign depends on its own signed precommitment and qualification.
    """
    probability = SAMPLING["probability"]
    target = probability(target, "maximum per-tape target")
    risk = probability(risk, "false approval risk")
    population, good, bad, unresolved = (
        tape_plan[key] for key in ("population", "certified_good", "certified_bad", "unresolved")
    )
    if (any(type(count) is not int or count < 0 for count in (population, good, bad, unresolved))
            or population == 0 or good + bad + unresolved != population):
        raise ValueError("expected a positive original population partitioned into good, bad and unresolved counts")

    packet = probability(audited_tape["packet_upper"], "existing audited packet upper bound")
    fixed = nonnegative(audited_tape["exterior_loss"], "audited exterior loss") + nonnegative(
        audited_tape["uncovered_loss"], "original uncovered loss")
    headroom = target - fixed
    existing = min(Fraction(1), fixed + packet)
    common = {
        "scope": "maximum_per_tape_target",
        "qualification": QUALIFICATION,
        "target": str(target),
        "false_approval_risk": str(risk),
        "population": population,
        "certified_good": good,
        "certified_bad": bad,
        "unresolved": unresolved,
        "fixed_loss": str(fixed),
        "packet_headroom": str(headroom),
        "existing_packet_upper": str(packet),
        "existing_audited_gap_upper": str(existing),
    }
    if existing <= target:
        # min(packet, 1) preserves the already sufficient audited bound.
        return {**common, "status": "already_fits_target", "maximum_allowed_bad": population,
                "packet_budget": "1", "projected_gap_upper": str(existing), "draws": 0}
    if headroom < 0:
        return {**common, "status": "infeasible_fixed_costs", "maximum_allowed_bad": None,
                "packet_budget": None, "projected_gap_upper": None}

    maximum = population * headroom.numerator // headroom.denominator
    budget = Fraction(maximum, population)
    replacement = SAMPLING["plan"](population, good, bad, budget, risk)
    status = replacement["status"]
    if status == "budget_proven":
        replacement["draws"] = 0
    projected = None if status == "budget_violated" else str(min(Fraction(1), fixed + min(packet, budget)))
    return {**common, **replacement, "packet_budget": str(budget), "projected_gap_upper": projected}
