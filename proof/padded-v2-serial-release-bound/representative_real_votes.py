"""Replay original deployed-real stopped votes for a representative environment pair."""

from fractions import Fraction
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
REAL = "fv-zdr/padded-v2-private-environment-real-transfer/v2"
TARGET_LAW = "fv-zdr/padded-v2-private-environment-target-real-law/v1"
ROSTER = "fv-zdr/padded-v2-private-environment-real-roster/v1"
REALIZATION = "fv-zdr/padded-v2-private-environment-real-realization/v1"
ARMS = ("reference_real", "target_real")


def endpoints(low, high):
    return {"lower": str(low), "upper": str(high)}


def scoped(document, format_name, context, fields, pricing, label):
    pricing.fields(document, ("format", "context", *fields), label)
    if document["format"] != format_name or pricing.canonical(document["context"]) != pricing.canonical(context):
        raise ValueError(f"{label} changes the original representative scope")


def original_weights(roster, context, pricing, identifiers):
    scoped(roster, ROSTER, context, ("rows",), pricing, "original deployed-real roster")
    weights = {}
    for occurrence, row in identifiers(roster["rows"], "occurrence_sha256", "original deployed-real occurrence"):
        pricing.fields(row, ("occurrence_sha256", "weight"), "original deployed-real occurrence")
        weights[occurrence] = pricing.natural(row["weight"], "original deployed-real weight")
    total = sum(weights.values())
    if total == 0:
        raise ValueError("original deployed-real roster needs positive total weight")
    return total, weights


def audit(real, full_scope, original, *, pricing, read):
    """Calculate a signed target-real minus reference-real gap on the checked original host law."""
    cap_fields = ("real_arm_gap_upper", "real_arm_evidence_sha256")
    cap = any(name in real for name in cap_fields) if type(real) is dict else False
    scoped(real, REAL, full_scope, ("tapes", *cap_fields) if cap else ("tapes",), pricing, "real-arm vote transfer")
    weights = {}
    for row in original["original_host_tapes"]:
        tape, weight = row["tape_sha256"], row["weight"]
        pricing.hash_pin(tape, "original host tape")
        pricing.natural(weight, "original host weight")
        if weight:
            weights[tape] = weights.get(tape, 0) + weight
    if not weights or type(real["tapes"]) is not dict or not real["tapes"].keys() <= weights.keys():
        raise ValueError("real-arm votes require original positive host support")

    middle = runpy.run_path(str(HERE / "middle_votes.py"))
    continuation = runpy.run_path(str(HERE.parent / "padded-v2-response-continuation-pricing/price.py"))
    identifiers = continuation["identifiers"]
    manifest = full_scope["reference_manifest_sha256"]
    reference_env, target_env = (full_scope[name] for name in
                                 ("reference_environment_sha256", "environment_sha256"))
    if (original["manifest_sha256"] != manifest or original["host_law_sha256"] != full_scope["conditional_host_law_sha256"]
            or original["installed_response_application"]["environment_sha256"] != reference_env
            or original["installed_response_application"]["terminal_test_sha256"] != full_scope["terminal_test_sha256"]
            or reference_env == target_env):
        raise ValueError("real-arm votes change the checked reference or target environment")

    def pinned(pin):
        pricing.hash_pin(pin, "deployed-real vote evidence")
        raw = read(pin)
        if type(raw) is not bytes or pricing.digest(raw) != pin:
            raise ValueError("bytes differ from selected SHA-256 for deployed-real vote evidence")
        return raw

    def parse(raw):
        return json.loads(raw, object_pairs_hook=pricing.unique)

    reviewed = {}
    if cap:
        reviewed["reviewed_real_gap_upper"] = str(pricing.probability(real["real_arm_gap_upper"], "reviewed real gap"))
        pinned(real["real_arm_evidence_sha256"])

    def arm(tape, name, inputs, environment):
        pricing.fields(inputs, ("law_sha256", "roster_sha256", "realization_sha256", "ballots"),
                       "deployed-real arm votes")
        law, roster, realization = (inputs[key] for key in ("law_sha256", "roster_sha256", "realization_sha256"))
        arm_scope = {**full_scope, "host_tape_sha256": tape, "arm": name, "arm_environment_sha256": environment}
        if name == "reference_real":
            certificate = original["fixed_tape_certificates"].get(tape, {}).get("reviewed_original_laws", {})
            if law != certificate.get("real", {}).get("review_sha256"):
                raise ValueError("real-arm votes change the reviewed reference real law")
            pinned(law)
        else:
            target_law = parse(pinned(law))
            scoped(target_law, TARGET_LAW, arm_scope, ("evidence_sha256",), pricing, "target deployed-real law")
            pinned(target_law["evidence_sha256"])
        roster_scope = {**arm_scope, "law_sha256": law}
        population = original_weights(parse(pinned(roster)), roster_scope, pricing, identifiers)
        realization_scope = {**roster_scope, "roster_sha256": roster}
        authority = parse(pinned(realization))
        scoped(authority, REALIZATION, realization_scope, ("evidence_sha256",), pricing, "deployed-real realization")
        pinned(authority["evidence_sha256"])
        ballot_scope = {**realization_scope, "realization_sha256": realization}
        report, interval = middle["acceptance"](inputs["ballots"], name, population, ballot_scope,
                                                pricing, pinned, parse, identifiers)
        return {**report, **{key: inputs[key] for key in ("law_sha256", "roster_sha256", "realization_sha256")}}, interval

    accum = {name: [Fraction(), Fraction()] for name in ARMS}
    reports = {}
    for tape, weight in weights.items():
        row = real["tapes"].get(tape)
        bounds = {}
        if row is None:
            bounds = {name: (Fraction(0), Fraction(1)) for name in ARMS}
            fields = {"basis": "unqualified_real_vote_tape",
                      "by_arm": {name: endpoints(*interval) for name, interval in bounds.items()}}
        else:
            pricing.fields(row, ARMS, "original host tape deployed-real votes")
            by_arm = {}
            for name, environment in zip(ARMS, (reference_env, target_env), strict=True):
                by_arm[name], bounds[name] = arm(tape, name, row[name], environment)
            fields = {"basis": "qualified_original_real_vote_rosters", "by_arm": by_arm}
        ref_low, ref_high = bounds["reference_real"]
        target_low, target_high = bounds["target_real"]
        reports[tape] = {"original_host_weight": weight, **fields,
                         "target_real_minus_reference_real": endpoints(target_low - ref_high, target_high - ref_low)}
        for name, (low, high) in bounds.items():
            accum[name][0] += weight * low
            accum[name][1] += weight * high

    total = sum(weights.values())
    ref_low, ref_high = (end / total for end in accum["reference_real"])
    target_low, target_high = (end / total for end in accum["target_real"])
    low, high = target_low - ref_high, target_high - ref_low
    return {
        "by_arm": {"reference_real": endpoints(ref_low, ref_high), "target_real": endpoints(target_low, target_high)},
        "by_host_tape": reports,
        "original_host_tape_mass": total,
        "target_real_minus_reference_real": endpoints(low, high),
        "reference_real_minus_target_real": endpoints(-high, -low),
        "symmetric_gap_upper": str(max(-low, high)),
        **reviewed,
    }
