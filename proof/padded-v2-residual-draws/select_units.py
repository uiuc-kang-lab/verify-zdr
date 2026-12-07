"""Resolve externally supplied residual ranks into original roster units."""

from bisect import bisect_right
from pathlib import Path
import re
import runpy


PLANNER = runpy.run_path(str(Path(__file__).resolve().parents[1] / "padded-v2-residual-sampling/plan.py"))["plan"]
CLASSES = {"synchronized": "certified_good", "witnessed_disagreement": "certified_bad", "residual": "unresolved"}
OCCURRENCE_FIELDS = {"index", "row_sha256", "weight", "classification"}


def validate_plan(plan):
    """Check the ordered residual ranges and the exact planner requirements."""
    if not isinstance(plan, dict) or type(plan.get("occurrences")) is not list:
        raise ValueError("expected an ordered original packet sampling plan")
    counts = dict.fromkeys(CLASSES.values(), 0)
    classifications = {}
    starts, ranges = [], []
    for index, occurrence in enumerate(plan["occurrences"]):
        if not isinstance(occurrence, dict):
            raise ValueError("expected an original occurrence object")
        classification = occurrence.get("classification")
        if type(classification) is not str or classification not in CLASSES:
            raise ValueError("invalid original occurrence classification")
        fields = OCCURRENCE_FIELDS | {"residual_start"} if classification == "residual" else OCCURRENCE_FIELDS
        if set(occurrence) != fields or type(occurrence["index"]) is not int or occurrence["index"] != index:
            raise ValueError("original occurrences must have exact consecutive indices and fields")
        pin = occurrence["row_sha256"]
        if not isinstance(pin, str) or re.fullmatch("[0-9a-f]{64}", pin) is None:
            raise ValueError("expected a lowercase SHA-256 for the original roster row")
        if classifications.setdefault(pin, classification) != classification:
            raise ValueError("repeated original row has inconsistent classifications")
        weight = occurrence["weight"]
        if type(weight) is not int or weight < 0:
            raise ValueError("expected nonnegative integer original occurrence weight")
        if classification == "residual":
            start = occurrence["residual_start"]
            if type(start) is not int or start != counts["unresolved"]:
                raise ValueError("residual occurrence offsets must be contiguous in original order")
            if weight:
                starts.append(start)
                ranges.append((index, pin))
        counts[CLASSES[classification]] += weight

    population = sum(counts.values())
    expected = PLANNER(population, counts["certified_good"], counts["certified_bad"],
                       plan.get("charge_budget"), plan.get("false_approval_risk"))
    for key, value in expected.items():
        if type(plan.get(key)) is not type(value) or plan[key] != value:
            raise ValueError(f"original packet sampling plan has inconsistent {key}")
    if expected["status"] == "budget_violated":
        raise ValueError("cannot draw from a plan whose packet budget was already violated")
    if expected["status"] == "budget_proven" and "draws" in plan:
        raise ValueError("a proven packet budget has no sampling draw count")
    return starts, ranges, counts["unresolved"], expected.get("draws", 0)


def select_units(plan, ranks):
    """Select each external index in its shrinking residual range."""
    starts, ranges, remaining, draws = validate_plan(plan)
    try:
        digits = iter(ranks)
    except TypeError as error:
        raise ValueError("expected an ordered sequence of supplied residual ranks") from error
    exhausted = object()
    swaps = {}
    selected = []
    for _ in range(draws):
        rank = next(digits, exhausted)
        if rank is exhausted:
            raise ValueError("supplied residual rank count does not match the required draw count")
        if type(rank) is not int or not 0 <= rank < remaining:
            raise ValueError("supplied residual rank is outside its shrinking range")
        residual_unit = swaps.pop(rank, rank)
        last = remaining - 1
        if rank != last:
            swaps[rank] = swaps.pop(last, last)
        remaining = last

        interval = bisect_right(starts, residual_unit) - 1
        index, pin = ranges[interval]
        selected.append({"residual_unit": residual_unit, "occurrence_index": index,
                         "row_sha256": pin, "unit_offset": residual_unit - starts[interval]})
    if next(digits, exhausted) is not exhausted:
        raise ValueError("supplied residual rank count does not match the required draw count")
    return selected
