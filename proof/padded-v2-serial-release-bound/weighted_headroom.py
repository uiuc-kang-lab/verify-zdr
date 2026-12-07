"""Compute conditional weighted headroom for replacing one signed tape budget."""
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
HEADROOM = runpy.run_path(str(HERE / "packet_headroom.py"))
PROBABILITY = HEADROOM["SAMPLING"]["probability"]
SCOPE = "original_weighted_target_with_other_signed_packet_budgets_fixed"


def aggregate_weights(tapes):
    """Combine repeat occurrences on the original positive tape support."""
    weights = {}
    for tape, weight in tapes:
        if type(tape) is not str or not tape or type(weight) is not int or weight < 0:
            raise ValueError("expected original tape identities and nonnegative integer weights")
        if weight:
            weights[tape] = weights.get(tape, 0) + weight
    if not weights:
        raise ValueError("the original host tape mass must be positive")
    return weights


def audited_terms(tape):
    """Return the two fixed loss terms combined, and the existing packet cap."""
    packet = PROBABILITY(tape["packet_upper"], "existing audited packet upper bound")
    nonnegative = HEADROOM["nonnegative"]
    fixed = (nonnegative(tape["exterior_loss"], "audited exterior loss")
             + nonnegative(tape["uncovered_loss"], "original uncovered loss"))
    return fixed, packet


def signed_census(tape_plan):
    """Return the population, certified counts, residual and signed integer cap."""
    population, good, bad, unresolved, cap = (
        tape_plan[key] for key in ("population", "certified_good", "certified_bad",
                                   "unresolved", "maximum_allowed_bad")
    )
    if (any(type(count) is not int or count < 0 for count in (population, good, bad, unresolved, cap))
            or population == 0 or good + bad + unresolved != population or cap > population):
        raise ValueError("expected the original population partition and its signed integer packet cap")
    return population, good, bad, unresolved, cap


def clipped_charge(fixed, known_packet, packet_budget):
    """Apply the release clipping rule to three exact rational inputs."""
    return Fraction(min(1, fixed + min(known_packet, packet_budget)))


def plan(tapes, plans, audited, target, risk):
    """Find each single-tape frontier under the fixed assessed weighted envelope."""
    target = PROBABILITY(target, "original weighted target")
    risk = PROBABILITY(risk, "false approval risk")
    weights = aggregate_weights(tapes)
    if weights.keys() != plans.keys() or weights.keys() != audited.keys():
        raise ValueError("signed plans and audited bounds must cover the original positive tape support")
    total = sum(weights.values())
    contributions, budgets, violated = {}, {}, set()
    for tape, weight in weights.items():
        population, _, bad, _, cap = signed_census(plans[tape])
        fixed, packet = audited_terms(audited[tape])
        budget = Fraction(cap, population)
        budgets[tape] = budget
        contributions[tape] = weight * clipped_charge(fixed, packet, budget)
        if bad > cap:
            violated.add(tape)

    subtotal = sum(contributions.values(), Fraction(0))
    target_total = target * total
    result = {}
    for tape, weight in weights.items():
        other_violations = len(violated) - int(tape in violated)
        common = {
            "scope": SCOPE,
            "qualification": HEADROOM["QUALIFICATION"],
            "target": str(target),
            "false_approval_risk": str(risk),
            "original_tape_mass": total,
            "selected_tape_weight": weight,
            "current_signed_packet_budget": str(budgets[tape]),
            "current_signed_budget_violated": tape in violated,
            "other_witnessed_violation_count": other_violations,
        }
        empty = {"packet_budget": None, "maximum_allowed_bad": None,
                 "local_target": None, "projected_gap_upper": None, "projected_weighted_gap_upper": None}
        if other_violations:
            result[tape] = {**common, **empty, "status": "other_tape_budget_violated",
                            "nominal_local_target": None, "other_weighted_gap_contribution": None}
            continue

        others = subtotal - contributions[tape]
        nominal = (target_total - others) / weight
        common.update(nominal_local_target=str(nominal), other_weighted_gap_contribution=str(others / total))
        if nominal < 0:
            result[tape] = {**common, **empty, "status": "infeasible_other_tapes"}
            continue

        local_target = min(Fraction(1), nominal)
        local = HEADROOM["plan"](plans[tape], audited[tape], local_target, risk)
        projected = local["projected_gap_upper"]
        result[tape] = {**local, **common, "local_target": str(local_target),
                        "projected_weighted_gap_upper": None if projected is None
                        else str((others + weight * Fraction(projected)) / total)}
    return result
