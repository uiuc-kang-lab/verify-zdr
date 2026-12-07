"""Translate certified lower masses into the existing exact kernel graph model."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
EXACT = runpy.run_path(str(HERE / "kernel_graph.py"))
FORMAT = "fv-zdr/padded-v2-execution-kernel-lower-graph/v1"


def private_symbols(*documents):
    # These are internal indices, never claims about protected evidence bytes.
    occupied = set()
    todo = list(documents)
    while todo:
        value = todo.pop()
        if isinstance(value, dict):
            todo.extend(value)
            todo.extend(value.values())
        elif isinstance(value, (list, tuple, set, frozenset)):
            todo.extend(value)
        elif isinstance(value, str):
            occupied.add(value)
    symbols = []
    candidate = 0
    while len(symbols) < 2:
        symbol = f"{candidate:064x}"
        candidate += 1
        if symbol not in occupied:
            symbols.append(symbol)
    return symbols


def complete_pair(pair, symbols, pricing):
    if pair is None:
        return None
    pricing.fields(pair, ("deployed", "modeled"), "paired lower execution kernel laws")
    sides = {}
    for side, symbol in zip(("deployed", "modeled"), symbols, strict=True):
        rows = pair[side]
        if type(rows) is not list:
            raise ValueError("a lower execution kernel law requires an ordered occurrence list")
        masses = {}
        for row in rows:
            pricing.fields(row, ("joint_outcome_sha256", "probability_lower"), "lower execution kernel outcome")
            outcome = row["joint_outcome_sha256"]
            pricing.hash_pin(outcome, "complete joint outcome")
            if outcome in masses:
                raise ValueError("duplicate complete outcome in one lower execution kernel law")
            masses[outcome] = pricing.probability(row["probability_lower"], "execution kernel lower mass")
        total = sum(masses.values(), Fraction())
        if total > 1:
            raise ValueError("execution kernel lower masses exceed one")
        if total < 1:
            masses[symbol] = 1 - total
        sides[side] = masses
    width = lcm(*(weight.denominator for masses in sides.values() for weight in masses.values()))
    return {side: [{"joint_outcome_sha256": pin, "weight": weight.numerator * (width // weight.denominator)}
                   for pin, weight in masses.items()] for side, masses in sides.items()}


def translate(document, pricing, *, reserved=()):
    pricing.fields(document, ("format", "reference_selection_sha256", "by_tape"), "lower execution kernel graph")
    if document["format"] != FORMAT:
        raise ValueError("unexpected lower execution kernel graph format")
    symbols = private_symbols(document, *reserved)
    tapes = document["by_tape"]
    if type(tapes) is not dict:
        raise ValueError("lower execution kernel graph requires original tape tables")
    compiled = {}
    for tape, arms in tapes.items():
        pricing.fields(arms, ("real", "ideal"), "lower execution kernel graph arms")
        compiled[tape] = {}
        for arm, inventory in arms.items():
            pricing.fields(inventory, ("initial", "levels"), "lower execution kernel graph arm")
            levels = inventory["levels"]
            if type(levels) is not list:
                raise ValueError("expected ordered lower execution kernel graph levels")
            translated = []
            for nodes in levels:
                if type(nodes) is not dict:
                    raise ValueError("expected matched nodes by outcome in each lower kernel graph level")
                out = {}
                for key, node in nodes.items():
                    pricing.fields(node, EXACT["NODE_FIELDS"], "matched lower execution kernel graph node")
                    actions = node["actions"]
                    if type(actions) is not dict:
                        raise ValueError("expected non-Stop action map at matched lower execution node")
                    out[key] = {**node, "actions": {
                        action: complete_pair(pair, symbols, pricing) for action, pair in actions.items()}}
                translated.append(out)
            compiled[tape][arm] = {"initial": complete_pair(inventory["initial"], symbols, pricing), "levels": translated}
    return {**document, "format": EXACT["FORMAT"], "by_tape": compiled}, symbols


def check(document, selection, support, fuel, pricing, allowed, *, return_graph=False):
    """Replay lower matching masses, optionally returning an exact history-check input."""
    compiled, symbols = translate(document, pricing, reserved=(selection, support, allowed))
    report, roles = EXACT["check"](compiled, selection, support, fuel, pricing, allowed)
    for symbol in symbols:
        roles.pop(f"execution_kernel.outcome.{symbol}", None)
    if return_graph:
        return report, roles, compiled
    return report, roles
