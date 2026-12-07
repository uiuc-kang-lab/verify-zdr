"""Replay reviewed primitive ceilings for one original V2 host tape."""
from fractions import Fraction
import json
from pathlib import Path

FORMAT = "fv-zdr/padded-v2-primitive-qualification-selection/v1"
STATEMENT = "fv-zdr/padded-v2-original-tape-primitive-qualification/v1"

ASSUMPTIONS = {
    "first_ddh": "clamped_x25519_encoded_point_ddh",
    "first_public_salt_extract": "fixed_public_noise_name_hmac_extraction_on_independent_encoded_points",
    "first_expand_hmac": "secret_key_hmac_sha256_prf",
    "second_extract_hmac": "secret_key_hmac_sha256_prf",
    "second_expand_hmac": "secret_key_hmac_sha256_prf",
    "split_extract_hmac": "secret_key_hmac_sha256_prf",
    "split_expand_hmac": "secret_key_hmac_sha256_prf",
    "request_full_block": "single_key_chacha20_transport_nonce_zero_full_block_prf",
    "response_full_block": "single_key_chacha20_transport_nonce_zero_full_block_prf",
}
TIERS = ("reviewed_concrete_bound", "reviewed_computational_assumption", "trivial_upper_one")
ROOT = Path(__file__).resolve().parents[2]
TRANSFER_SHA256 = "323d56056dd7bad8e26ff8ad25177c30aa2c0368d9ae5980869158e912797c56"
WEIGHTED_TRANSFER = ROOT / "proof/padded-first-ddh-weighted-transfer/evidence.json"
WEIGHTED_TRANSFER_SHA256 = "56c2abb3010bcc7b9fe2ab768bc43c0470f50d4ab508467c281019eefd87dfec"
UNIFORM_DDH_LAW = "uniform_nonzero_x25519_sign_classes_with_original_independent_reference"
DDH_ENCODING = "subgroup_generator_8_times_rfc_base_and_8_times_each_challenge_output"
X25519_ORDER_OFFSET = 27742317777372353535851937790883648493


def checked_transfer_proof(path, expected, pricing):
    raw = path.read_bytes()
    if pricing.digest(raw) != expected:
        raise ValueError("uniform DDH transfer receipt changed")
    proof = json.loads(raw, object_pairs_hook=pricing.unique)
    if proof["strict_flags"] != ["--no-cheating", "--compile"] or proof["verified"] <= 0:
        raise ValueError("uniform DDH transfer needs a strict verification receipt")
    for name, pin in proof["inputs_sha256"].items():
        source = Path(name)
        if source.is_absolute() or ".." in source.parts or pricing.digest((ROOT / source).read_bytes()) != pin:
            raise ValueError(f"uniform DDH transfer input changed: {name}")


def reference_ddh(transfer, claim, ceiling, pricing):
    evidence = ("uniform_bound_sha256", "endpoint_correspondence_sha256")
    pricing.fields(transfer, ("law", "encoding", "proof_sha256", "upper", "through_time", "through_accesses", *evidence),
                   "reviewed uniform-reference DDH transfer")
    if (transfer["law"] != UNIFORM_DDH_LAW or transfer["encoding"] != DDH_ENCODING
            or transfer["proof_sha256"] != TRANSFER_SHA256):
        raise ValueError("uniform DDH transfer requires the checked nonzero sign-class law and X25519 encoding")
    pricing.natural(transfer["through_time"], "uniform DDH through time", claim["through_time"])
    pricing.natural(transfer["through_accesses"], "uniform DDH through accesses", claim["through_accesses"])
    checked_transfer_proof(WEIGHTED_TRANSFER, WEIGHTED_TRANSFER_SHA256, pricing)

    missing = X25519_ORDER_OFFSET
    classes = (1 << 251) + (missing - 1) // 2
    pair_tv = 1 - Fraction((classes - missing) ** 2, classes ** 2)
    upper = pricing.probability(transfer["upper"], "uniform-reference DDH upper")
    required = min(1, upper + 2 * pair_tv)
    if ceiling < required:
        raise ValueError("submitted DDH ceiling omits the two-endpoint sampling transfer")
    files = {f"qualified_primitive.first_ddh.{name}": transfer[name] for name in evidence}
    for label, pin in files.items():
        pricing.hash_pin(pin, label)
    return {"law": UNIFORM_DDH_LAW, "encoding": DDH_ENCODING, "proof_sha256": TRANSFER_SHA256,
            "weighted_endpoint_proof_sha256": WEIGHTED_TRANSFER_SHA256,
            "uniform_reference_upper": str(upper),
            "pair_variation": str(pair_tv), "endpoint_allowance": str(2 * pair_tv),
            "required_clamped_upper": str(required)}, files


def reviewer_pin(expected, pricing):
    if type(expected) is not dict or "reviewer_key_sha256" not in expected:
        raise ValueError("primitive qualification needs the independently selected reviewer")
    reviewer = expected["reviewer_key_sha256"]
    pricing.hash_pin(reviewer, "independently selected primitive reviewer key")
    return reviewer


def replay(document, expected, config, pricing):
    """Validate an authenticated statement against the precise submitted claims."""
    reviewer = reviewer_pin(expected, pricing)
    pricing.fields(document, ("format", "context", "roles"), "reviewed primitive qualification")
    if document["format"] != STATEMENT or pricing.canonical(document["context"]) != pricing.canonical(expected):
        raise ValueError("primitive qualification belongs to a different original pricing context")

    domains = pricing.subject_scope(config)
    if domains.keys() != ASSUMPTIONS.keys():
        raise ValueError("primitive qualification roles differ from the selected pricing theorem")
    claims = config["primitives"]
    upper, missing = pricing.primitive_price(claims, domains)
    if missing:
        raise ValueError("primitive qualification requires all nine submitted pricing roles")
    reviewed = document["roles"]
    pricing.fields(reviewed, tuple(domains), "reviewed primitive roles")

    files = {}
    report = {}
    for role, domain in domains.items():
        record = reviewed[role]
        fields = ("assumption", "tier", "claim")
        if role == "first_ddh" and type(record) is dict and "reference_transfer" in record:
            fields += ("reference_transfer",)
        pricing.fields(record, fields, role + " qualification")
        assumption = ASSUMPTIONS[role]
        if record["assumption"] != assumption:
            raise ValueError(f"{role} qualification uses a different primitive assumption")
        tier = record["tier"]
        if type(tier) is not str or tier not in TIERS:
            raise ValueError(f"{role} qualification has an unknown evidence tier")
        claim = claims[role]
        if pricing.canonical(record["claim"]) != pricing.canonical(claim):
            raise ValueError(f"{role} qualification differs from its exact submitted claim")
        ceiling = pricing.probability(claim["upper"], role + " upper")
        if tier == "trivial_upper_one" and ceiling != 1:
            raise ValueError(f"{role} trivial evidence tier requires upper one")
        files[f"qualified_primitive.{role}.evidence"] = claim["evidence_sha256"]
        report[role] = {
            "assumption": assumption,
            "tier": tier,
            "scope_sha256": domain["scope_sha256"],
            "evidence_sha256": claim["evidence_sha256"],
            "upper": str(ceiling),
            "through_time": claim["through_time"],
            "through_accesses": claim["through_accesses"],
            "required_time": domain["scope"]["limits"]["complete_tester_time"],
            "required_accesses": domain["challenge_accesses"],
        }
        if "reference_transfer" in record:
            if tier == "trivial_upper_one":
                raise ValueError("uniform-reference DDH transfer needs reviewed reference evidence")
            transfer, transfer_files = reference_ddh(record["reference_transfer"], claim, ceiling, pricing)
            report[role]["reference_transfer"] = transfer
            files.update(transfer_files)
    return {
        "status": "conditional_reviewed_primitive_claims",
        "reviewer_key_sha256": reviewer,
        "single_worker_primitive_upper": str(upper),
        "roles": report,
    }, files


def load(selection, expected, config, pricing, read_signed):
    """Replay the selected signed statement using the independently fixed reviewer."""
    pins = ("statement_sha256", "signature_sha256", "reviewer_key_sha256")
    pricing.fields(selection, ("format", *pins), "primitive qualification selection")
    if selection["format"] != FORMAT:
        raise ValueError("unexpected primitive qualification selection")
    files = {f"qualified_primitive.{field}": selection[field] for field in pins}
    for role, pin in files.items():
        pricing.hash_pin(pin, role)
    if selection["reviewer_key_sha256"] != reviewer_pin(expected, pricing):
        raise ValueError("primitive statement key differs from the independently selected reviewer")

    document = read_signed({
        "statement_sha256": selection["statement_sha256"],
        "signature_sha256": selection["signature_sha256"],
        "observer_key_sha256": selection["reviewer_key_sha256"],
    })
    report, evidence = replay(document, expected, config, pricing)
    return {
        **report,
        "statement_sha256": selection["statement_sha256"],
        "signature_sha256": selection["signature_sha256"],
    }, {**files, **evidence}
