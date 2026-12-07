"""Match a pinned V2 pricing request and its evidence files before evaluation."""
import argparse
from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat

HERE = Path(__file__).resolve().parent
PRICING = HERE.parent / "padded-v2-release-pricing/check.py"
FORMAT = "fv-zdr/padded-v2-pricing-evidence-replay/v1"


def pricing_module():
    spec = importlib.util.spec_from_file_location("v2_worker_pricing", PRICING)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@contextmanager
def regular_file(path):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError(f"expected a regular file at {path}")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            yield stream
    finally:
        os.close(fd)


def evidence_roles(pricing, config):
    roles = {
        **{f"subject.{key}": config["subject"][key] for key in pricing.SUBJECT_FIELDS},
        "limits": config["limits"]["evidence_sha256"],
    }
    for index, entry in enumerate(config["workers"]):
        if entry is not None:
            pricing.fields(entry, ("reach_upper", "evidence_sha256"), "worker reach certificate")
            roles[f"worker.{index}.reach"] = entry["evidence_sha256"]
    claims = config["primitives"]
    if not isinstance(claims, dict) or set(claims) - pricing.LEAVES.keys():
        raise ValueError("unexpected primitive slot")
    for role, claim in claims.items():
        pricing.fields(claim, ("upper", "scope_sha256", "evidence_sha256", "through_time",
                               "through_accesses"), role)
        roles[f"primitive.{role}"] = claim["evidence_sha256"]
    outer = config["outer"]
    pricing.fields(outer, ("real", "ideal"), "outer comparisons")
    for orientation, arm in outer.items():
        pricing.fields(arm, ("width", "depth", "roots", "evidence_sha256"), orientation)
        roles[f"outer.{orientation}.branch_and_marginal"] = arm["evidence_sha256"]
    for orientation, entry in pricing.partial_packet_entries(config).items():
        roles[f"partial_packet.{orientation}.uncovered_weight"] = entry["evidence_sha256"]
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    return roles


def matched_files(directory, roles):
    records = {}
    for role, expected in sorted(roles.items()):
        if expected in records:
            continue
        digest = hashlib.sha256()
        length = 0
        with regular_file(directory / expected) as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
                length += len(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"evidence digest mismatch for {role}")
        records[expected] = {"sha256": expected, "bytes": length}
    return {role: records[expected] for role, expected in sorted(roles.items())}


def replay(request, expected_request_sha256, evidence_directory):
    pricing = pricing_module()
    pricing.hash_pin(expected_request_sha256, "independently selected request digest")
    with regular_file(request) as stream:
        raw = stream.read()
    if pricing.digest(raw) != expected_request_sha256:
        raise ValueError("request differs from the independently selected SHA-256")
    config = json.loads(raw, object_pairs_hook=pricing.unique)
    pricing.subject_scope(config)
    roles = evidence_roles(pricing, config)
    files = matched_files(evidence_directory, roles)
    arithmetic = pricing.evaluate(config)
    premises = [
        "operator approval and an authorized witness for the selected release",
        "applicability of the workload and complete tester resource bounds",
        "valid primitive and reach claims for the original adaptive tester",
        "deployment marginal and branch certificates at the original addressed cuts",
    ]
    if "partial_packet" in config:
        premises.append("partial packet correspondence and uncovered weight in each declared original arm")
    return {
        "format": FORMAT,
        "status": "verified_input_bytes_and_conditional_arithmetic",
        "request_sha256": expected_request_sha256,
        "evidence": files,
        "conditional_arithmetic": arithmetic,
        "release_status": "requires_independent_qualification",
        "independent_premises": premises,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--expected-request-sha256", required=True)
    parser.add_argument("--evidence-directory", required=True, type=Path)
    try:
        report = replay(**vars(parser.parse_args()))
        print(json.dumps(report, indent=2, sort_keys=True))
    except (OSError, ValueError) as exc:
        parser.exit(1, str(exc) + "\n")
