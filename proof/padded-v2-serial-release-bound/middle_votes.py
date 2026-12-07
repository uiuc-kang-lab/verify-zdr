"""Price the reviewed ideal and original alternate stopped vote marginals."""

from fractions import Fraction


AUDIT = "fv-zdr/padded-v2-response-middle-vote-audit/v1"
IDEAL_ROSTER = "fv-zdr/padded-v2-response-middle-reviewed-ideal-roster/v1"
SCORED_PROOF = "fv-zdr/padded-v2-response-middle-scored-proof/v1"
ARMS = ("reviewed_ideal", "alternate")
IDEAL_SCOPE = ("manifest_sha256", "host_tape_sha256", "terminal_test_sha256", "reviewed_ideal_law_sha256")
CONTEXT = (*IDEAL_SCOPE, "installation_sha256", "environment_sha256", "limit",
           "original_law_sha256", "qualification_sha256")


def require_context(actual, expected, pricing, label):
    if pricing.canonical(actual) != pricing.canonical(expected):
        raise ValueError(f"{label} changes the selected original context")


def ideal_weights(document, context, pricing, identifiers):
    label = "reviewed ideal original roster"
    pricing.fields(document, ("format", "context", "rows"), label)
    if document["format"] != IDEAL_ROSTER:
        raise ValueError("wrong format for reviewed ideal original roster")
    require_context(document["context"], {name: context[name] for name in IDEAL_SCOPE}, pricing, label)
    weights = {}
    for occurrence, row in identifiers(document["rows"], "occurrence_sha256", label):
        pricing.fields(row, ("occurrence_sha256", "weight"), label)
        weights[occurrence] = pricing.natural(row["weight"], "reviewed ideal original occurrence weight")
    total = sum(weights.values())
    if total == 0:
        raise ValueError("reviewed ideal original roster must have positive total weight")
    return total, weights


def acceptance(rows, arm, population, scope, pricing, read, parse, identifiers):
    total, weights = population
    true_weight = false_weight = 0
    for occurrence, row in identifiers(rows, "occurrence_sha256", "scored original occurrence"):
        pricing.fields(row, ("occurrence_sha256", "scored_proof_sha256"), "scored original occurrence")
        if occurrence not in weights:
            raise ValueError(f"scored occurrence is outside the original {arm} roster")
        proof = parse(read(row["scored_proof_sha256"]))
        pricing.fields(proof, ("format", "context", "arm", "occurrence_sha256", "ballot", "evidence_sha256"),
                       "scored endpoint proof")
        if proof["format"] != SCORED_PROOF or proof["arm"] != arm or proof["occurrence_sha256"] != occurrence:
            raise ValueError("scored proof changes the original arm or occurrence")
        require_context(proof["context"], scope, pricing, "scored endpoint proof")
        if type(proof["ballot"]) is not bool:
            raise ValueError("scored original ballot must be Boolean")
        read(proof["evidence_sha256"])
        if proof["ballot"]:
            true_weight += weights[occurrence]
        else:
            false_weight += weights[occurrence]

    lower, upper = Fraction(true_weight, total), Fraction(total - false_weight, total)
    return {
        "original_weight": total,
        "qualified_true_weight": true_weight,
        "qualified_false_weight": false_weight,
        "unknown_weight": total - true_weight - false_weight,
        "lower": str(lower),
        "upper": str(upper),
    }, (lower, upper)


def audit(audit_pin, context, pricing, read, parse, continuation):
    """Replay a signed selection's sparse endpoint proofs at the exact original marginals."""
    pricing.fields(context, CONTEXT, "selected middle endpoint context")
    for name in CONTEXT:
        if name != "limit":
            pricing.hash_pin(context[name], name)
    limit = context["limit"]
    if limit is not None and (type(limit) is not int or not 0 <= limit < continuation["RANK_COUNT"]):
        raise ValueError("installed response limit must be null or a u64")

    def pinned(pin):
        pricing.hash_pin(pin, "middle endpoint evidence")
        raw = read(pin)
        if type(raw) is not bytes or pricing.digest(raw) != pin:
            raise ValueError("bytes differ from selected SHA-256 for middle endpoint evidence")
        return raw

    document = parse(pinned(audit_pin))
    pricing.fields(document, ("format", "context", "reviewed_ideal_roster_sha256", "ballots"), "middle vote audit")
    if document["format"] != AUDIT:
        raise ValueError("wrong format for middle vote audit")
    require_context(document["context"], context, pricing, "middle vote audit")
    pricing.fields(document["ballots"], ARMS, "sparse middle endpoint ballots")

    ideal_pin = document["reviewed_ideal_roster_sha256"]
    identifiers = continuation["identifiers"]
    ideal = ideal_weights(parse(pinned(ideal_pin)), context, pricing, identifiers)
    alternate = continuation["roster"](parse(pinned(context["original_law_sha256"])),
                                       context["installation_sha256"], limit)
    environment = context["environment_sha256"]
    if alternate.keys() != {environment}:
        raise ValueError("alternate roster differs from the single selected original environment")
    populations = {"reviewed_ideal": ideal, "alternate": alternate[environment]}
    scope = {**context, "reviewed_ideal_roster_sha256": ideal_pin}
    reports, bounds = {}, {}
    for arm in ARMS:
        reports[arm], bounds[arm] = acceptance(document["ballots"][arm], arm, populations[arm], scope,
                                               pricing, pinned, parse, identifiers)

    ideal_lower, ideal_upper = bounds["reviewed_ideal"]
    alternate_lower, alternate_upper = bounds["alternate"]
    lower, upper = ideal_lower - alternate_upper, ideal_upper - alternate_lower
    return {
        "audit_sha256": audit_pin,
        "reviewed_ideal_roster_sha256": ideal_pin,
        "by_arm": reports,
        "reviewed_ideal_minus_alternate": {"lower": str(lower), "upper": str(upper)},
        "alternate_minus_reviewed_ideal": {"lower": str(-upper), "upper": str(-lower)},
        "symmetric_gap_upper": str(max(-lower, upper)),
    }
