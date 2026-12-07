"""Choose a simultaneously feasible packet budget on the original host-tape law."""
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
WEIGHTED = runpy.run_path(str(HERE / "weighted_headroom.py"))
SAMPLING = WEIGHTED["HEADROOM"]["SAMPLING"]


def plan(tapes, plans, audited, target, risk, *, worst_law=None):
    weights = WEIGHTED["aggregate_weights"](tapes)
    if weights.keys() != plans.keys() or weights.keys() != audited.keys():
        raise ValueError("joint planning requires the original positive tape support")
    target = SAMPLING["probability"](target, "original weighted target")
    risk = SAMPLING["probability"](risk, "false approval risk")
    census = {t: WEIGHTED["signed_census"](plans[t]) for t in weights}
    populations = {row[0] for row in census.values()}
    if len(populations) != 1:
        raise ValueError("joint packet planning requires one shared original roster size")
    population = populations.pop()
    terms = {t: WEIGHTED["audited_terms"](audited[t]) for t in weights}
    total_weight = sum(weights.values())
    clipped = WEIGHTED["clipped_charge"]

    def charge(tape, limit):
        return clipped(*terms[tape], Fraction(limit, population))

    def aggregate(caps):
        if worst_law is not None:
            return worst_law(caps)
        return sum(weight * caps[t] for t, weight in weights.items()) / total_weight

    def ceiling(floor):
        return aggregate({t: charge(t, max(floor, census[t][2])) for t in weights})

    best_possible = ceiling(0)
    scope = "original_weighted_host_tape_law" if worst_law is None else "qualified_common_host_law_intervals"
    report = {"scope": scope, "target": str(target),
              "qualification": "hypothetical_replan_requires_new_signed_precommitment_and_original_qualification",
              "population": population, "false_approval_risk": str(risk),
              "minimum_possible_envelope_gap_upper": str(best_possible)}
    if best_possible > target:
        return {**report, "status": "infeasible_with_known_failures",
                "minimum_packet_cap": None, "charge_budget_by_tape": None}

    # At every floor, the vector max(floor, witnessed bad) has the smallest
    # admissible charge on every tape. Failure rules out every larger floor.
    low = population if ceiling(population) <= target else 0
    high = population + 1
    while high - low > 1:
        middle = (low + high) // 2
        if ceiling(middle) <= target:
            low = middle
        else:
            high = middle

    budgets, draws = {}, {}
    for t, (_, good, bad, _, _) in census.items():
        limit = max(low, bad)
        if charge(t, limit) == charge(t, population):
            limit = population
        budget = Fraction(limit, population)
        budgets[t] = str(budget)
        fresh = SAMPLING["plan"](population, good, bad, budget, risk)
        if fresh["status"] == "budget_violated":
            raise ValueError("joint packet budget is below its original witnessed failure count")
        draws[t] = fresh.get("draws", 0)
    projected = aggregate({t: clipped(*terms[t], Fraction(budgets[t])) for t in weights})
    if projected != ceiling(low) or projected > target:
        raise ValueError("joint packet cap map does not reproduce its weighted projection")
    next_ceiling = ceiling(low + 1) if low < population else None
    if next_ceiling is not None and next_ceiling <= target:
        raise ValueError("the next joint packet cap floor still fits the target")
    return {**report, "status": "feasible", "minimum_packet_cap": low,
            ("original_weighted_gap_upper" if worst_law is None else "worst_gap_upper"): str(projected),
            "next_floor_gap_upper": str(next_ceiling) if next_ceiling is not None else None,
            "charge_budget_by_tape": budgets, "draws_by_tape": draws,
            "total_draws": sum(draws.values())}
