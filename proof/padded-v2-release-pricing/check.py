"""Price the selected V2 worker fee and weighted branch reserves exactly."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
FORMAT = "fv-zdr/padded-native-v2-worker-pricing/v1"
POLICY = "65b02e2fa311490b41abb3e931f6b88a3454d1811166a981450e6c617fc27012"
REFERENCES = (
    "proof/padded-public-salt-extract/extract.rs",
    "proof/padded-odh-traffic/odh_traffic.rs",
    "proof/padded-handshake-traffic/continuation.rs",
    "proof/padded-second-mix/second_mix.rs",
    "proof/padded-split-law/split_law.rs",
    "proof/padded-split-traffic/comparison.rs",
    "proof/padded-two-starts/two.rs",
    "proof/packet-hkdf-prf/reduction.rs",
    "proof/padded-selected-send/selected.rs",
    "proof/padded-duplex-privacy/duplex.rs",
    "proof/packet-traffic-privacy/traffic.rs",
    "proof/packet-exposed-tester-work/blocks.rs",
    "proof/packet-exposed-tester-work/work.rs",
    "proof/padded-interleaved-roster/tester.rs",
    "proof/padded-interleaved-roster/work.rs",
    "proof/padded-interleaved-primitive-work/scans.rs",
    "proof/padded-sensitive-worker-cost/sensitive.rs",
    "proof/padded-packet-roster-bridge/packet_rate.rs",
    "proof/padded-branch-reply-envelope/branch.rs",
    "proof/padded-host-envelope-composition/composition.rs",
    "tee/release/run_padded_v2.py",
)
REFERENCE_SET = "a620889e1cab77c17612b04640f717d44e6c5fdf71488519a16d3c4438db78c6"
PARTIAL_PACKET_REFERENCES = (
    "proof/padded-bounded-packet-rate-gap/gap.rs",
    "proof/padded-partial-packet-realization/partial.rs",
    "proof/padded-partial-packet-realization/partial_application.rs",
)
PARTIAL_PACKET_REFERENCE_SET = "ab964f2880ae3c4b58f4e2c76ea3b93e730cd66ef05cc1627c99df06552f4919"
# Send::valid applies the same plaintext ceiling in both directions.
MAX_TRAFFIC_PLAINTEXT = 61_454
MAX_FULL_BLOCK_ACCESSES = 1 + (MAX_TRAFFIC_PLAINTEXT + 63) // 64
# The same ceiling covers both copies of its role in the single-worker fee.
# q counts challenger accesses, not the tester's own primitive operations.
LEAVES = {
    "first_ddh": ("one related-or-independent encoded DH point", 1, 32),
    "first_public_salt_extract": ("fixed Noise-name HMAC versus uniform PRK", 1, 32),
    "first_expand_hmac": ("secret-key HMAC expansion PRF", 2, 33),
    "second_extract_hmac": ("secret-key HMAC extraction PRF", 1, 32),
    "second_expand_hmac": ("secret-key HMAC expansion PRF", 2, 33),
    "split_extract_hmac": ("secret-key empty-input HMAC extraction PRF", 1, 0),
    "split_expand_hmac": ("secret-key HMAC expansion PRF", 2, 33),
    "request_full_block": ("single-key ChaCha20 full-block PRF at transport nonce zero", MAX_FULL_BLOCK_ACCESSES, 16),
    "response_full_block": ("single-key ChaCha20 full-block PRF at transport nonce zero", MAX_FULL_BLOCK_ACCESSES, 16),
}
SUBJECT_FIELDS = ("workload_sha256", "roster_sha256", "tester_domain_sha256")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def fields(value, expected, label):
    if not isinstance(value, dict) or set(value) != set(expected):
        raise ValueError(f"wrong fields for {label}")


def hash_pin(value, label):
    if not isinstance(value, str) or re.fullmatch("[0-9a-f]{64}", value) is None:
        raise ValueError(f"expected a lowercase SHA-256 for {label}")


def natural(value, label, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f"expected an integer >= {minimum} for {label}")
    return value


def probability(value, label):
    if type(value) is int:
        result = Fraction(value)
    elif isinstance(value, str) and re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", value):
        result = Fraction(value)
    else:
        raise ValueError(f"expected an exact rational for {label}")
    if not 0 <= result <= 1:
        raise ValueError(f"expected a probability for {label}")
    return result


def subject_scope(config):
    expected = ("format", "subject", "limits", "precision", "roster_mass",
                "workers", "primitives", "outer", "target")
    if isinstance(config, dict) and "partial_packet" in config:
        expected += ("partial_packet",)
    fields(config, expected, "pricing request")
    if config["format"] != FORMAT:
        raise ValueError("unexpected pricing format")
    partial_packet_entries(config)
    fields(config["subject"], SUBJECT_FIELDS, "pricing subject")
    for name in SUBJECT_FIELDS:
        hash_pin(config["subject"][name], name)
    limits = config["limits"]
    fields(limits, ("time_unit", "complete_tester_time", "fuel", "evidence_sha256"), "tester limits")
    if not isinstance(limits["time_unit"], str) or not limits["time_unit"].strip():
        raise ValueError("a common tester time unit is required")
    natural(limits["complete_tester_time"], "complete tester time")
    natural(limits["fuel"], "original roster driver fuel")
    hash_pin(limits["evidence_sha256"], "tester limits evidence")
    worker_count = len(config["workers"]) if isinstance(config["workers"], list) else None
    if worker_count is None:
        raise ValueError("expected original ordered worker roster")
    references = {name: digest((ROOT / name).read_bytes()) for name in REFERENCES}
    if digest(canonical(references)) != REFERENCE_SET:
        raise ValueError("normalized V2 fee or branch proof inputs changed")
    scope = {
        "format": FORMAT, "policy_sha256": POLICY,
        "subject": config["subject"], "limits": limits, "workers": worker_count,
        "roster_mass": natural(config["roster_mass"], "original packet roster mass", 1),
        "proof_source_sha256": references,
    }
    domains = {}
    for role, (challenge, queries, length) in LEAVES.items():
        domain = {"role": role, "challenge": challenge, "copies": 2,
                  "challenge_accesses": queries, "max_single_input_bytes": length,
                  "measure": "absolute acceptance probability difference",
                  "orientations": "both", "scope": scope}
        domains[role] = {"scope_sha256": digest(canonical(domain)), **domain}
    return domains


def primitive_price(claims, domains):
    if not isinstance(claims, dict) or set(claims) - domains.keys():
        raise ValueError("unexpected primitive slot")
    prices = {}
    for role, claim in claims.items():
        fields(claim, ("upper", "scope_sha256", "evidence_sha256", "through_time",
                       "through_accesses"), role)
        domain = domains[role]
        hash_pin(claim["evidence_sha256"], role + " evidence")
        if claim["scope_sha256"] != domain["scope_sha256"]:
            raise ValueError(f"{role} has a different primitive domain")
        natural(claim["through_time"], role + " through time", domain["scope"]["limits"]["complete_tester_time"])
        natural(claim["through_accesses"], role + " through accesses", domain["challenge_accesses"])
        prices[role] = probability(claim["upper"], role + " upper")
    missing = sorted(domains.keys() - prices.keys())
    return 2 * sum(prices.values()) if not missing else None, missing


def worker_cap(entry, price, precision, fresh_stop):
    reach = Fraction(1)
    method = "universal_reach"
    if entry is not None:
        fields(entry, ("reach_upper", "evidence_sha256"), "worker reach certificate")
        hash_pin(entry["evidence_sha256"], "worker reach evidence")
        reach = probability(entry["reach_upper"], "worker reach")
        method = "certified_reach"
    if fresh_stop:
        reach, method = Fraction(0), "fresh_stop"
    elif price is not None and price < reach:
        reach, method = price, "primitive_price"
    cap = (precision * reach.numerator + reach.denominator - 1) // reach.denominator
    return {"basis": method, "unrounded_upper": str(reach), "integer_cap": cap}


def exterior(arm, label):
    fields(arm, ("width", "depth", "roots", "evidence_sha256"), label)
    width = natural(arm["width"], label + " ticket width", 1)
    depth = natural(arm["depth"], label + " depth")
    hash_pin(arm["evidence_sha256"], label + " branch and marginal evidence")
    if not isinstance(arm["roots"], list):
        raise ValueError(f"expected original weighted roots for {label}")
    volume = width ** depth
    attached_weight = retained = 0
    for root in arm["roots"]:
        fields(root, ("weight", "reserve"), label + " weighted root")
        weight = natural(root["weight"], label + " root weight")
        reserve = natural(root["reserve"], label + " root reserve")
        if reserve > volume:
            raise ValueError(f"root reserve exceeds its full tape volume in {label}")
        attached_weight += weight
        retained += weight * reserve
    total = attached_weight * volume
    if total == 0:
        raise ValueError(f"{label} has no positive setup mass")
    return {"total": total, "retained": retained}, Fraction(total - retained, total), attached_weight


def partial_packet_entries(config):
    if "partial_packet" not in config:
        return {}
    entries = config["partial_packet"]
    if not isinstance(entries, dict) or not entries or entries.keys() - {"real", "ideal"}:
        raise ValueError("expected real or ideal partial packet claims")
    for orientation, entry in entries.items():
        label = f"{orientation} partial packet claim"
        expected = ("uncovered_weight", "evidence_sha256")
        if isinstance(entry, dict) and "total_weight" in entry:
            expected += ("total_weight",)
        fields(entry, expected, label)
        hash_pin(entry["evidence_sha256"], label + " evidence")
        natural(entry["uncovered_weight"], label + " uncovered weight")
        if "total_weight" in entry:
            natural(entry["total_weight"], label + " total weight", 1)
    return entries


def partial_packet_charge(entry, weight, roster, orientation):
    if entry is None:
        return {"basis": "assumed_exact_correspondence", "uncovered_weight": 0,
                "total_weight": weight, "charge": "0"}, Fraction(0)
    label = f"{orientation} partial packet claim"
    if weight % roster:
        raise ValueError(f"{label} original attached root weight must be a positive multiple of packet roster mass")
    if entry.get("total_weight", weight) != weight:
        raise ValueError(f"{label} total weight differs from the original attached roots")
    uncovered = entry["uncovered_weight"]
    if uncovered > weight:
        raise ValueError(f"{label} uncovered weight exceeds the original attached roots")
    charge = Fraction(uncovered, weight)
    return {"basis": "certified_uncovered_weight", "uncovered_weight": uncovered, "total_weight": weight,
            "charge": str(charge)}, charge


def partial_packet_sources():
    references = {name: digest((ROOT / name).read_bytes()) for name in PARTIAL_PACKET_REFERENCES}
    if digest(canonical(references)) != PARTIAL_PACKET_REFERENCE_SET:
        raise ValueError("partial packet correspondence proof inputs changed")
    return references


def evaluate(config, *, same_row_mass=None):
    domains = subject_scope(config)
    precision = natural(config["precision"], "packet precision", 1)
    roster = next(iter(domains.values()))["scope"]["roster_mass"]
    target = probability(config["target"], "application gap target")
    price, missing = primitive_price(config["primitives"], domains)
    fuel = config["limits"]["fuel"]
    count = len(config["workers"])
    if same_row_mass is None:
        workers = [worker_cap(row, price, precision, fuel <= 1) for row in config["workers"]]
        fee = roster * sum(row["integer_cap"] for row in workers)
        packet_report = {"missing_primitive_slots": missing,
                         "single_worker_primitive_upper": None if price is None else str(price), "workers": workers}
    else:
        if count != 1:
            raise ValueError("same-row pricing requires the original singleton roster")
        mass = natural(same_row_mass, "qualified same-row ballot weight")
        if mass > roster:
            raise ValueError("same-row ballot weight exceeds the original roster mass")
        fee = precision * mass
        packet_report = {"packet_basis": "original_same_row_ballot_disagreements"}
    middle = Fraction(fee, precision * roster)
    fields(config["outer"], ("real", "ideal"), "outer comparisons")
    real, left, real_weight = exterior(config["outer"]["real"], "deployment real to packet real")
    ideal, right, ideal_weight = exterior(config["outer"]["ideal"], "packet ideal to deployment ideal")
    partial_report = {}
    partial_loss = Fraction(0)
    if "partial_packet" in config:
        entries = config["partial_packet"]
        partial_real, real_loss = partial_packet_charge(entries.get("real"), real_weight, roster, "real")
        partial_ideal, ideal_loss = partial_packet_charge(entries.get("ideal"), ideal_weight, roster, "ideal")
        partial_loss = real_loss + ideal_loss
        partial_report = {
            "partial_packet": {"real": partial_real, "ideal": partial_ideal},
            "partial_packet_proof_source_sha256": partial_packet_sources(),
            "headroom_after_outer_and_partial_losses": str(target - left - right - partial_loss),
        }
    raw = middle + left + right + partial_loss
    capped = min(raw, Fraction(1))
    scans = min(4 * (count - 1), 2 * fuel) if count else 0
    return {
        "status": "conditional_arithmetic_only",
        "input_sha256": digest(canonical(config)),
        "scope": next(iter(domains.values()))["scope"],
        **packet_report,
        "other_worker_local_traffic_seals_per_full_tester": scans,
        "outer": {"real": dict(real, loss=str(left)), "ideal": dict(ideal, loss=str(right))},
        "fee_upper": fee, "fee_denominator": precision * roster, "packet_upper": str(middle),
        "raw_gap_upper": str(raw), "clipped_gap_upper": str(capped), "target": str(target),
        "headroom_after_outer_losses": str(target - left - right),
        "fits_target_conditionally": capped <= target,
        **partial_report,
    }


def unique(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("inspect", "evaluate"))
    parser.add_argument("request", type=Path)
    args = parser.parse_args()
    try:
        config = json.loads(args.request.read_bytes(), object_pairs_hook=unique)
        result = (subject_scope if args.action == "inspect" else evaluate)(config)
        print(json.dumps(result, indent=2, sort_keys=True))
    except (OSError, ValueError) as exc:
        parser.exit(1, str(exc) + "\n")
