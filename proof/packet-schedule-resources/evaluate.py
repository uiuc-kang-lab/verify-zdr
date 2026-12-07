"""Specialize a checked receive-cost assumption to a publicly quota-governed scheduler."""
import argparse
from fractions import Fraction
import json
from math import prod
from pathlib import Path
import sys

from stage import DEFAULT_ROOT, require_hash

AUTH_RECEIPT = "2d3dd0cdfbc43eaeee4bf7d43b10ded2bea7602ab0ed231260e4efaee8eb6795"


def predecessor(root):
    directory = root / "proof/packet-authentication-cost"
    receipt = directory / "evidence.json"
    require_hash(receipt, AUTH_RECEIPT)
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    for name, expected in pins.items():
        require_hash(root / name, expected)
    sys.path.insert(0, str(directory))
    import cost
    return cost


def evaluate(document, quotas, weight, root=DEFAULT_ROOT):
    if type(weight) is not int or weight <= 0:
        raise ValueError("expected a positive integer experiment weight")
    cost = predecessor(root)
    domain, parent_contributions = cost.calculation(document)
    channels = sorted(cost.risk.resources.PORTS)
    if not isinstance(quotas, dict) or set(quotas) != set(channels):
        raise ValueError("quotas must name each of the seven traffic input ports exactly once")
    if any(type(q) is not int or not 0 <= q < 2**64 for q in quotas.values()):
        raise ValueError("each quota must fit an unsigned 64-bit word")
    budget = domain["budget"]
    _, calls, terms = cost.scope(domain["query"], budget["epochs"], budget["attempts"], budget["public_commands"])
    caps = dict(domain["outer_resource_caps"])
    for channel in channels:
        name = "#" + channel
        caps[name] = min(caps[name], quotas[channel])

    # Keep the full parent primitive/time domain, even when a query is never called.
    upper = {name: cost.risk.ratio(cost.supported(row, "upper"))
             for name, row in document["primitive_upper"].items()}
    reciprocal = cost.risk.RECIPROCAL
    upper[reciprocal] = Fraction(1, document["hashoutput_cardinality"]["lower"])
    ordered = [caps[name] for name in cost.risk.COUNTS]
    contributions = dict.fromkeys(upper, Fraction())
    for coefficient, powers, leaf_index in terms:
        family = calls[leaf_index].partition("(")[0]
        if coefficient < 0 or any(exponent < 0 for _, exponent in powers):
            raise ValueError("outer monomial must be nonnegative and monotone")
        factor = coefficient * prod(ordered[index] ** exponent for index, exponent in powers)
        contributions[family] += factor * upper[family]
    for family, value in contributions.items():
        if value > parent_contributions[family]:
            raise ValueError("quota bound exceeds the original supported family bound")

    bound = sum(contributions.values(), Fraction())
    return {
        "query": domain["query"], "game_sha256": domain["game_sha256"],
        "expression_sha256": domain["expression_sha256"],
        "primitive_domain_sha256": cost.risk.digest(domain),
        "assumptions_sha256": cost.risk.digest(document),
        "quota": {channel: quotas[channel] for channel in channels},
        "outer_caps": caps, "numerator": bound.numerator, "denominator": bound.denominator,
        "experiment_weight": weight,
        "failure_tickets_upper": min(weight, weight * bound.numerator // bound.denominator),
        "family_contributions": {family: [value.numerator,value.denominator] for family,value in contributions.items()},
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("assumptions", type=Path, help="filled packet-authentication-cost template")
    cli.add_argument("quotas", type=Path, help="predeclared seven-port limits supplied to Quota::new")
    cli.add_argument("--weight", type=int, required=True)
    cli.add_argument("--source-root", type=Path, default=DEFAULT_ROOT)
    args = cli.parse_args()
    try:
        result = evaluate(json.loads(args.assumptions.read_bytes()), json.loads(args.quotas.read_bytes()),
                          args.weight, args.source_root)
    except (OSError, ValueError) as error:
        cli.exit(1, str(error) + "\n")
    print(json.dumps(result, sort_keys=True, indent=2))
