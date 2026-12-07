"""Audit one deployment-to-reference mismatch ceiling per cut from finite joint laws."""
from fractions import Fraction

FORMAT = "fv-zdr/padded-v2-execution-kernel-tables/v1"


def histogram(rows, roles, pricing):
    if type(rows) is not list:
        raise ValueError("an execution kernel requires an ordered occurrence list")
    weights = {}
    for row in rows:
        pricing.fields(row, ("joint_outcome_sha256", "weight"), "execution kernel outcome")
        outcome = row["joint_outcome_sha256"]
        pricing.hash_pin(outcome, "complete joint outcome")
        roles[f"execution_kernel.outcome.{outcome}"] = outcome
        weights[outcome] = weights.get(outcome, 0) + pricing.natural(row["weight"], "joint outcome weight")
    total = sum(weights.values())
    if total == 0:
        raise ValueError("an execution kernel law has no positive mass")
    return weights, total


def cut_mismatch(cases, roles, pricing):
    if type(cases) is not dict:
        raise ValueError("an execution kernel cut requires its matched history/action cases")
    # Omitting the entire inventory for a cut earns no continuation credit.
    largest = Fraction(0 if cases else 1)
    for key, pair in cases.items():
        pricing.hash_pin(key, "execution kernel case")
        roles[f"execution_kernel.case.{key}"] = key
        if pair is None:
            largest = Fraction(1)
            continue
        pricing.fields(pair, ("deployed", "modeled"), "paired execution kernel laws")
        actual, n = histogram(pair["deployed"], roles, pricing)
        reference, m = histogram(pair["modeled"], roles, pricing)
        # Match equal complete outcomes on their common denominator. Pair
        # remaining mass arbitrarily to preserve both original marginals.
        overlap = sum(min(weight * m, reference.get(outcome, 0) * n) for outcome, weight in actual.items())
        largest = max(largest, 1 - Fraction(overlap, n * m))
    return largest


def check(document, selection, schedules, support, fuel, pricing):
    pricing.fields(document, ("format", "reference_selection_sha256", "by_tape"), "execution kernel tables")
    reference = {k: v for k, v in selection.items() if k not in ("qualification_sha256", "execution_law_transfer")}
    if document["format"] != FORMAT or document["reference_selection_sha256"] != pricing.digest(pricing.canonical(reference)):
        raise ValueError("execution kernel tables belong to a different reference selection")
    tables = document["by_tape"]
    if (type(tables) is not dict or type(schedules) is not dict
            or tables.keys() != support.keys() or schedules.keys() != tables.keys()):
        raise ValueError("execution kernels and schedules need the exact original positive tape support")
    roles, report = {}, {}
    for tape, arms in tables.items():
        pricing.fields(arms, ("real", "ideal"), "execution kernel arms")
        pricing.fields(schedules[tape], ("real", "ideal"), "execution transfer arms")
        report[tape] = {}
        for arm, inventory in arms.items():
            claimed = schedules[tape][arm]
            pricing.fields(claimed, ("initial_mismatch_upper", "round_mismatch_uppers"), "execution transfer schedule")
            pricing.fields(inventory, ("initial", "rounds"), "execution kernel inventory")
            rounds, bounds = inventory["rounds"], claimed["round_mismatch_uppers"]
            if type(rounds) is not list or type(bounds) is not list or not len(rounds) == len(bounds) == fuel:
                raise ValueError("execution kernel rounds must match original fuel")
            initial = cut_mismatch(inventory["initial"], roles, pricing)
            steps = [cut_mismatch(cases, roles, pricing) for cases in rounds]
            for value, cap in zip([initial, *steps], [claimed["initial_mismatch_upper"], *bounds], strict=True):
                if value > pricing.probability(cap, "execution mismatch allowance"):
                    raise ValueError("execution kernel mismatch exceeds the selected allowance")
            report[tape][arm] = {"initial_mismatch_upper": str(initial),
                                 "round_mismatch_uppers": [str(step) for step in steps]}
    return report, roles
