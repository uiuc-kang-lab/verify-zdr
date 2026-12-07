"""Check the modeled work budget for each terminal singleton V2 tester."""

import json
from pathlib import Path

FORMAT = "fv-zdr/padded-v2-terminal-singleton-tester-cost/v1"
ROOT = Path(__file__).resolve().parents[2]
METER_RECEIPT = ROOT / "proof/padded-v2-serial-terminal-tester-work/evidence.json"
METER_SHA256 = "758fe03e3e78ac3345e62bb6793b19e2f0a272f1e7f9b23e8f64b9d5caad2d05"
PROFILE_SHA256 = "5312b194694238e5cf1b9ddf6dd004cb194eab209b79c40ca36ea34919ec0e81"
TERMINAL_PROOFS = {
    "early_terminal": "b7d355c1ed8743a42f097ae4403a6c32a969489f8bc7a8e3b0760f4ab51c06ae",
    "optional_ticket": "6b0a8321cb323749c5ceeca8bc7774cef271802cbd1cae713859bf0947ac0fd1",
}
CALLBACKS = ("choose", "receive", "test")
OVERHEAD = ("setup", "population_sampling", "focused_challenge", "local_crypto", "other")
SHARED = ("workload_sha256", "roster_sha256", "roster_mass", "workers", "fuel")
SCOPE_PINS = (
    "profile_sha256", "proof_sha256", "host_law_sha256", "host_policy_sha256",
    "policy_sha256", "terminal_test_sha256", "host_tape_sha256", "tester_domain_sha256",
    "workload_sha256", "roster_sha256", "meter_sha256",
)
SCOPE_FIELDS = (*SCOPE_PINS, "proof_mode", "roster_mass", "workers", "fuel", "time_unit", "complete_tester_time")


def checked_meter(pricing):
    """Authenticate the checked callback theorem and its original sources."""
    raw = METER_RECEIPT.read_bytes()
    if pricing.digest(raw) != METER_SHA256:
        raise ValueError("terminal singleton tester receipt differs from its qualified pin")
    proof = json.loads(raw, object_pairs_hook=pricing.unique)
    if (proof["strict_flags"] != ["--no-cheating", "--compile"]
            or type(proof["verified_joined_graph"]) is not int
            or proof["verified_joined_graph"] <= 0):
        raise ValueError("terminal singleton tester requires a strict verification receipt")
    for name, digest in proof["inputs_sha256"].items():
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or pricing.digest((ROOT / path).read_bytes()) != digest:
            raise ValueError(f"changed terminal singleton tester proof input: {name}")
    return METER_SHA256


def _request_scope(config, pricing):
    subject = config["subject"]
    limits = config["limits"]
    if type(config["workers"]) is not list:
        raise ValueError("expected the original ordered tester roster")
    return {
        "tester_domain_sha256": subject["tester_domain_sha256"],
        "workload_sha256": subject["workload_sha256"],
        "roster_sha256": subject["roster_sha256"],
        "roster_mass": config["roster_mass"],
        "workers": len(config["workers"]),
        "fuel": limits["fuel"],
        "time_unit": limits["time_unit"],
        "complete_tester_time": limits["complete_tester_time"],
    }


def _validate_scope(selected, config, pricing):
    pricing.fields(selected, SCOPE_FIELDS, "terminal singleton tester cost scope")
    for field in SCOPE_PINS:
        pricing.hash_pin(selected[field], field)
    mode = selected["proof_mode"]
    if (type(mode) is not str or mode not in TERMINAL_PROOFS
            or selected["proof_sha256"] != TERMINAL_PROOFS[mode]
            or selected["profile_sha256"] != PROFILE_SHA256
            or selected["meter_sha256"] != METER_SHA256):
        raise ValueError("tester meter needs the selected terminal serial V2 profile and proof")
    if type(selected["workers"]) is not int or selected["workers"] != 1:
        raise ValueError("tester meter needs exactly one original roster worker")
    pricing.natural(selected["roster_mass"], "original roster mass", 1)
    pricing.natural(selected["fuel"], "original tester fuel")
    pricing.natural(selected["complete_tester_time"], "complete tester time")
    unit = selected["time_unit"]
    if type(unit) is not str or not unit.strip():
        raise ValueError("tester meter needs a common cost unit")
    actual = _request_scope(config, pricing)
    if pricing.canonical({field: selected[field] for field in actual}) != pricing.canonical(actual):
        raise ValueError("tester meter scope differs from the selected conditional price request")


def scope(selection, host_policy, tape_pin, config, pricing):
    """Construct the expected scope from independently selected release inputs."""
    if host_policy is None or "host_policy_sha256" not in selection:
        raise ValueError("tester meter needs the selected original host policy and terminal test")
    if host_policy["host_law_sha256"] != selection["host_law_sha256"] or tape_pin not in host_policy["choices"]:
        raise ValueError("tester meter needs the original tape on the selected host law")
    expected = {
        "profile_sha256": selection["profile_sha256"],
        "proof_mode": selection.get("proof_mode", "direct_return"),
        "proof_sha256": selection["proof_sha256"],
        "host_law_sha256": selection["host_law_sha256"],
        "host_policy_sha256": selection["host_policy_sha256"],
        "policy_sha256": host_policy["policy_sha256"],
        "terminal_test_sha256": host_policy["terminal_test_sha256"],
        "host_tape_sha256": tape_pin,
        "meter_sha256": METER_SHA256,
        **_request_scope(config, pricing),
    }
    shared = {field: expected[field] for field in SHARED}
    if pricing.canonical(shared) != pricing.canonical(selection["shared"]):
        raise ValueError("tester meter changes the selected release workload, roster or fuel")
    _validate_scope(expected, config, pricing)
    return expected


def replay(document, expected, config, pricing):
    """Price an authenticated per-tape cost statement with the verified open budget.

    The authority supplies upper prices for each callback and the aggregate
    overhead across all invocations of the complete primitive-role tester.
    """
    _validate_scope(expected, config, pricing)
    pricing.fields(document, ("format", "context", "callbacks", "roles"), "terminal singleton tester costs")
    if document["format"] != FORMAT or pricing.canonical(document["context"]) != pricing.canonical(expected):
        raise ValueError("tester cost statement belongs to a different original scope")
    pricing.fields(document["callbacks"], CALLBACKS, "qualified callback prices")
    costs = {kind: pricing.natural(document["callbacks"][kind], kind + " callback price") for kind in CALLBACKS}
    fuel = expected["fuel"]
    counts = {"choose": 2 * fuel, "receive": 2 * fuel, "test": 1}
    per_invocation = sum(counts[kind] * costs[kind] for kind in CALLBACKS)

    pricing.fields(document["roles"], tuple(pricing.LEAVES), "complete primitive tester roles")
    claims = config["primitives"]
    if type(claims) is not dict or claims.keys() - pricing.LEAVES.keys():
        raise ValueError("unexpected priced primitive role")
    prices = {}
    for role, record in document["roles"].items():
        pricing.fields(record, ("tester_invocations", "overhead"), role + " complete tester cost")
        repeat = pricing.natural(record["tester_invocations"], role + " tester invocation cap", 1)
        pricing.fields(record["overhead"], OVERHEAD, role + " aggregate overhead")
        overhead = {kind: pricing.natural(record["overhead"][kind], role + " " + kind + " cost")
                    for kind in OVERHEAD}
        required = repeat * per_invocation + sum(overhead.values())
        if role in claims:
            ceiling = pricing.natural(claims[role]["through_time"], role + " through time")
            if ceiling < required:
                raise ValueError(f"{role} primitive through time omits qualified tester work")
        prices[role] = {
            "tester_invocations": repeat,
            "callback_cost": repeat * per_invocation,
            "overhead": overhead,
            "complete_modeled_work": required,
        }
    maximum = max(row["complete_modeled_work"] for row in prices.values())
    if expected["complete_tester_time"] < maximum:
        raise ValueError("declared complete tester time omits qualified tester work")
    return {
        "status": "conditional_modeled_tester_work",
        "meter_sha256": METER_SHA256,
        "host_tape_sha256": expected["host_tape_sha256"],
        "time_unit": expected["time_unit"],
        "declared_complete_tester_time": expected["complete_tester_time"],
        "callbacks_per_invocation": counts,
        "outside_worker_setup": 0,
        "outside_worker_traffic_seals": 0,
        "roles": prices,
        "max_complete_modeled_work": maximum,
    }
