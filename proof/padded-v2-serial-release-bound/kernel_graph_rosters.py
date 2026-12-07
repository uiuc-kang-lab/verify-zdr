"""Replay protected original conditional rosters for lower kernel graph claims."""

from collections import Counter
from fractions import Fraction
from itertools import chain


FORMAT = "fv-zdr/padded-v2-execution-kernel-rosters/v1"
LABELS = "fv-zdr/padded-v2-execution-kernel-roster/v1"
LAW = "fv-zdr/padded-v2-execution-kernel-original-roster/v1"
LOWER_GRAPH = "fv-zdr/padded-v2-execution-kernel-lower-graph/v1"
CONTEXT = ("kernel_graph_sha256", "tape_sha256", "arm", "side", "depth",
           "from_outcome_sha256", "action_sha256")


def slot_key(context):
    return tuple(context[field] for field in CONTEXT)


def conditional_slots(graph, graph_pin):
    # Intake already checked the unmodified lower graph and its exact reachability.
    slots = {}
    for tape, arms in graph["by_tape"].items():
        for arm, record in arms.items():
            initial = ((0, None, None, record["initial"]),)
            rounds = ((depth, origin, action, pair)
                      for depth, nodes in enumerate(record["levels"])
                      for origin, node in nodes.items()
                      for action, pair in node["actions"].items())
            for depth, origin, action, pair in chain(initial, rounds):
                if pair is None:
                    continue
                for side, claims in pair.items():
                    key = (graph_pin, tape, arm, side, depth, origin, action)
                    slots[key] = claims
    return slots


def original_weights(document, context, pricing, keep):
    pricing.fields(document, ("format", "context", "occurrences"), "original conditional law roster")
    if document["format"] != LAW or pricing.canonical(document["context"]) != pricing.canonical(context):
        raise ValueError("original conditional law roster names a different graph slot")
    rows = document["occurrences"]
    if type(rows) is not list:
        raise ValueError("expected ordered original conditional law occurrences")
    weights = {}
    for row in rows:
        pricing.fields(row, ("occurrence_sha256", "weight"), "original conditional law occurrence")
        occurrence = keep("occurrence", row["occurrence_sha256"])
        if occurrence in weights:
            raise ValueError("duplicate original conditional law occurrence")
        weights[occurrence] = pricing.natural(row["weight"], "original conditional law occurrence weight")
    total = sum(weights.values())
    if not total:
        raise ValueError("original conditional law roster must have positive total weight")
    return weights, total


def classified_weights(labels, weights, pricing, keep):
    if type(labels) is not list:
        raise ValueError("expected sparse original occurrence labels")
    seen = set()
    classified = Counter()
    for row in labels:
        pricing.fields(row, ("occurrence_sha256", "joint_outcome_sha256"), "original occurrence label")
        occurrence = row["occurrence_sha256"]
        pricing.hash_pin(occurrence, "labeled original occurrence")
        if occurrence in seen:
            raise ValueError("duplicate label for an original conditional law occurrence")
        if occurrence not in weights:
            raise ValueError("outcome label names an occurrence outside the original conditional law roster")
        seen.add(occurrence)
        outcome = keep("classified_outcome", row["joint_outcome_sha256"])
        classified[outcome] += weights[occurrence]
    return classified


def check(document, graph, graph_pin, pricing, read_roster):
    """Verify arithmetic under qualification of the protected law rosters and sparse labels.

    The reader verifies the expected digest and strict JSON for every protected
    document. The graph is the validated lower source before histogram translation.
    """
    pricing.hash_pin(graph_pin, "selected lower kernel graph")
    pricing.fields(document, ("format", "kernel_graph_sha256", "rosters"), "execution kernel roster selection")
    if (document["format"] != FORMAT or document["kernel_graph_sha256"] != graph_pin
            or graph.get("format") != LOWER_GRAPH):
        raise ValueError("kernel roster selection names a different lower kernel graph")
    roster_pins = document["rosters"]
    if type(roster_pins) is not list:
        raise ValueError("expected a list of protected execution kernel roster selections")
    remaining = conditional_slots(graph, graph_pin)
    reports, roles = {}, {}

    def keep(role, pin):
        pricing.hash_pin(pin, role)
        roles[f"execution_kernel_roster.{role}.{pin}"] = pin
        return pin

    for roster_pin in roster_pins:
        keep("labels", roster_pin)
        if roster_pin in reports:
            raise ValueError("duplicate protected kernel roster selection")
        roster = read_roster(roster_pin)
        pricing.fields(roster, ("format", "context", "original_law_sha256", "labels"), "protected kernel roster")
        context = roster["context"]
        pricing.fields(context, CONTEXT, "conditional kernel roster context")
        for field in ("kernel_graph_sha256", "tape_sha256"):
            pricing.hash_pin(context[field], field)
        for field in ("from_outcome_sha256", "action_sha256"):
            if context[field] is not None:
                pricing.hash_pin(context[field], field)
        pricing.natural(context["depth"], "roster origin depth")
        if roster["format"] != LABELS or context["arm"] not in ("real", "ideal") or context["side"] not in (
                "deployed", "modeled"):
            raise ValueError("unsupported conditional kernel roster context")
        slot = slot_key(context)
        if slot not in remaining:
            raise ValueError("kernel roster names a duplicate or unselected conditional law slot")
        claims = remaining.pop(slot)
        law = keep("original_law", roster["original_law_sha256"])
        weights, total = original_weights(read_roster(law), context, pricing, keep)
        classified = classified_weights(roster["labels"], weights, pricing, keep)
        covered = sum(classified.values())
        bounds = {}
        for claim in claims:
            outcome = claim["joint_outcome_sha256"]
            asserted = pricing.probability(claim["probability_lower"], "selected execution kernel lower mass")
            audited = Fraction(classified[outcome], total)
            if asserted > audited:
                raise ValueError("execution kernel lower mass exceeds its classified original roster weight")
            bounds[outcome] = {"classified_weight": classified[outcome], "audited_lower": str(audited),
                               "claimed_lower": str(asserted)}
        reports[roster_pin] = {"context": context, "original_law_sha256": law, "original_weight": total,
                               "classified_weight": covered, "unclassified_weight": total - covered,
                               "bounds_by_outcome": bounds}
    if any(pricing.probability(row["probability_lower"], "selected execution kernel lower mass")
           for claims in remaining.values() for row in claims):
        raise ValueError("kernel rosters must cover every side with a positive selected conditional lower mass")
    return {"status": "conditional_on_qualified_original_rosters_and_outcome_labels", "by_roster": reports}, roles
