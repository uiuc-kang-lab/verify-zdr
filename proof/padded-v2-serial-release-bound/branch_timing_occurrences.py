"""Preserve exact original ticket occurrences while qualifying continuation edges."""

from collections import Counter
from copy import deepcopy


SIDES = ("left", "right")


def qualified_joint(data, certified, width, pricing, positive_scale):
    """Keep the original coupling and erase unsupported continuation claims."""
    rows = data["joint"]
    if type(rows) is not list:
        raise ValueError("expected the original joint outcome table")
    masses = {side: Counter() for side in SIDES}
    count, filtered = 0, []
    for row in rows:
        pricing.fields(row, ("left", "right", "weight", "continuation"), "joint outcome row")
        weight = pricing.natural(row["weight"], "original joint weight")
        indices = {side: pricing.natural(row[side], f"{side} original outcome index") for side in SIDES}
        eligible = True
        for side, index in indices.items():
            if index >= len(data[side]):
                raise ValueError("joint row indexes a different original table")
            masses[side][index] += weight
            eligible = eligible and index in certified[side]
        count += weight
        filtered.append(row if eligible else {**row, "continuation": None})
    joint_scale = positive_scale(count, width)
    for side in SIDES:
        weights = [row["weight"] for row in data[side]]
        own_scale = positive_scale(sum(weights), width)
        if any(own_scale * weight != joint_scale * masses[side][index] for index, weight in enumerate(weights)):
            raise ValueError(f"joint table changes an original {side} occurrence marginal")
    return filtered


def replay(document, *, legacy, timing, pricing, **scope):
    if timing is None or not scope["optional_ticket"] or scope["host_policy"] is None:
        raise ValueError("occurrence timing requires original optional tickets and signed reached actions")

    # The previous verifier reads the joint list after its timing callback.
    # Only this private view changes. The signed branch and every edge's
    # original indices and weight stay intact.
    def filter_timing(index, action, action_table, roles):
        certified = timing(index, action, action_table, roles)
        action_table["joint"] = qualified_joint(action_table, certified, document["width"], pricing,
                                                legacy["positive_scale"])
        return set()

    result, roles = legacy["replay"](deepcopy(document), timing=filter_timing, pricing=pricing, **scope)
    return {**result, "timing_credit_scope": "original_occurrences"}, roles
