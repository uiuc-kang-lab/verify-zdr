"""Replay a closed finite graph of qualified matched execution kernels."""
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
HISTOGRAM = runpy.run_path(str(HERE / "execution_kernel_audit.py"))["histogram"]
FORMAT = "fv-zdr/padded-v2-execution-kernel-graph/v1"
NODE_FIELDS = ("public_history_sha256", "stopped", "deployed_stop_vote", "modeled_stop_vote", "actions")


def positive_overlap(pair, roles, pricing):
    """Return positive matched masses under count-preserving equal-key coupling."""
    if pair is None:
        return {}
    pricing.fields(pair, ("deployed", "modeled"), "paired execution kernel laws")
    deployed, n = HISTOGRAM(pair["deployed"], roles, pricing)
    modeled, m = HISTOGRAM(pair["modeled"], roles, pricing)
    denominator = n * m
    overlap = {}
    for key in deployed.keys() & modeled.keys():
        mass = min(deployed[key] * m, modeled[key] * n)
        if mass:
            overlap[key] = Fraction(mass, denominator)
    return overlap


def arm_graph(arm, fuel, pricing, allowed, roles):
    pricing.fields(arm, ("initial", "levels"), "execution kernel graph arm")
    levels = arm["levels"]
    if type(levels) is not list or len(levels) != fuel + 1:
        raise ValueError("execution kernel graph levels must match original fuel plus one")
    initial = positive_overlap(arm["initial"], roles, pricing)
    reachable = set(initial)
    cached = []
    for depth, nodes in enumerate(levels):
        if type(nodes) is not dict or nodes.keys() != reachable:
            raise ValueError("execution kernel graph level must cover the exact reachable matched outcomes")
        following, parsed = set(), {}
        for key, node in nodes.items():
            pricing.fields(node, NODE_FIELDS, "matched execution kernel graph node")
            view = node["public_history_sha256"]
            pricing.hash_pin(view, "original public history")
            roles[f"execution_kernel.public_history.{view}"] = view
            for field in ("stopped", "deployed_stop_vote", "modeled_stop_vote"):
                if type(node[field]) is not bool:
                    raise ValueError(f"execution kernel graph {field} must be Boolean")
            stop_matches = int(node["deployed_stop_vote"] == node["modeled_stop_vote"])
            actions = node["actions"]
            if type(actions) is not dict:
                raise ValueError("expected non-Stop action map at matched execution node")
            if node["stopped"] or depth == fuel:
                if actions:
                    raise ValueError("stopped or fuel-exhausted execution nodes must have empty actions")
            else:
                if view not in allowed:
                    raise ValueError("live execution kernel graph node lacks a signed public action registry")
                if actions.keys() != allowed[view]:
                    raise ValueError("execution kernel graph node must cover the exact registered non-Stop actions")
            outgoing = []
            for action, pair in actions.items():
                pricing.hash_pin(action, "original authorized action")
                roles[f"execution_kernel.action.{action}"] = action
                overlap = positive_overlap(pair, roles, pricing)
                following.update(overlap)
                outgoing.append(overlap)
            parsed[key] = (stop_matches, outgoing)
        cached.append(parsed)
        reachable = following

    # An independent local minimum at every full matched node gives a
    # lower survival bound for policies restricted to the public projection.
    survivor = {}
    for nodes in reversed(cached):
        values = {}
        for key, (stop_matches, outgoing) in nodes.items():
            worst = Fraction(stop_matches)
            for overlap in outgoing:
                action = sum((mass * survivor[child] for child, mass in overlap.items()), Fraction(0))
                worst = min(worst, action)
            values[key] = worst
        survivor = values
    retained = sum((mass * survivor[key] for key, mass in initial.items()), Fraction(0))
    return {"mismatch_upper": str(1 - retained), "retained_lower": str(retained),
            "reachable_nodes_by_level": [len(nodes) for nodes in cached]}


def check(document, selection, support, fuel, pricing, allowed):
    """Check all reachable matched cuts and return a separate bound for each arm."""
    pricing.fields(document, ("format", "reference_selection_sha256", "by_tape"), "execution kernel graph")
    reference = {key: value for key, value in selection.items()
                 if key not in ("qualification_sha256", "execution_law_transfer")}
    if (document["format"] != FORMAT
            or document["reference_selection_sha256"] != pricing.digest(pricing.canonical(reference))):
        raise ValueError("execution kernel graph belongs to a different reference selection")
    pricing.natural(fuel, "original execution fuel")
    if type(allowed) is not dict:
        raise ValueError("expected original signed public action registry")
    tables = document["by_tape"]
    if type(tables) is not dict or tables.keys() != support.keys():
        raise ValueError("execution kernel graph needs the exact original positive tape support")

    report, roles = {}, {}
    for tape, arms in tables.items():
        pricing.fields(arms, ("real", "ideal"), "execution kernel graph arms")
        report[tape] = {which: arm_graph(arm, fuel, pricing, allowed, roles) for which, arm in arms.items()}
    return report, roles
