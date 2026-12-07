"""Reconstruct and verify an independently endorsed native x86 V2 session."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NATIVE = ROOT / "proof/padded-x86-nitro"
sys.path[:0] = [str(ROOT / "tee/release"), str(NATIVE)]

import gate
import native_client_session as native
import padded_qualification as padded
import qualify_witnessed_session as witness
import run_padded_v2 as launcher
from qualify_offer import read_bounded, sha

PURPOSE = "fv-zdr/native-x86-padded-v2-archival-review/v1"
PROFILE_IMAGE = "09cc0e9bb2123c8413ff9606318b5523f2299d94ae2c4e7a1625388f7228130a"
POLICY_BYTES = 675
SIGNATURE_LIMIT = 8192
MAX_SOCKET_CALLS = 2 * padded.MAX_CAPTURE + 1
CAPTURE_LIMITS = {
    "policy.json": POLICY_BYTES,
    "public-frames.bin": padded.MAX_CAPTURE,
    "socket-returns.json": 160 * MAX_SOCKET_CALLS + 1024,
    "summary.json": 16_384,
    "launch.json": 16_384,
    "result.json": 64_000,
    "launch-inputs.json": 4096,
    "native-process.json": 4096,
    "cleanup.log": 16_384,
}


def snapshot_archive(source, dest, policy):
    if {path.name for path in source.iterdir()} != CAPTURE_LIMITS.keys():
        raise ValueError("expected the native client session archive files")
    dest.mkdir()
    for name, size in CAPTURE_LIMITS.items():
        data = read_bounded(source / name, size)
        if name == "policy.json" and data != policy:
            raise ValueError("archive policy differs from the operator-signed policy")
        (dest / name).write_bytes(data)


def selected_service(policy):
    raw = (NATIVE / "image-evidence.json").read_bytes()
    if sha(raw) != PROFILE_IMAGE:
        raise ValueError("selected image evidence changed")
    image = json.loads(raw)
    config = json.loads(policy)
    service = image["customer_files"]["rootfs/service"]
    model = image["customer_files"]["rootfs/model.bf16"]
    deployment = config["manifest"]
    if (service["sha256"] != deployment["executable_sha256"]
            or model != {"sha256": deployment["model_sha256"], "bytes": deployment["model_bytes"]}
            or image["pcrs"] != {name: config[name.lower()] for name in ("PCR0", "PCR1", "PCR2")}):
        raise ValueError("selected image evidence disagrees with the signed policy")
    return image, service, deployment


def prepare(work, *, client, policy, operator_key, observer_key, expected_operator_spki,
            expected_observer_spki, verifier, expected_verifier_sha256, archive):
    operator = work / "operator.pub"
    observer = work / "observer.pub"
    operator_pin, operator_identity = witness.snapshot_public(operator_key, operator)
    observer_pin, observer_identity = witness.snapshot_public(observer_key, observer)
    if operator_pin != expected_operator_spki or observer_pin != expected_observer_spki:
        raise ValueError("public key differs from the independently selected SPKI")
    if operator_identity == observer_identity:
        raise ValueError("operator and observer have the same signing components")

    policy_copy = work / "policy.json"
    policy_copy.write_bytes(read_bounded(policy, POLICY_BYTES))
    signature = read_bounded(policy.with_name(policy.name + ".sig"), SIGNATURE_LIMIT)
    policy_copy.with_name(policy_copy.name + ".sig").write_bytes(signature)
    approved = gate.verify_signature(policy_copy, operator)
    if sha(approved) != launcher.POLICY:
        raise ValueError("policy outside the selected native V2 profile")
    image, service, deployment = selected_service(approved)

    binary = read_bounded(client, launcher.CLIENT_BYTES)
    if len(binary) != launcher.CLIENT_BYTES or sha(binary) != launcher.CLIENT:
        raise ValueError("client outside the selected native V2 profile")
    client_copy = work / "client"
    client_copy.write_bytes(binary)
    archive_copy = work / "session"
    snapshot_archive(archive, archive_copy, approved)
    replayed = native.replay(verifier, expected_verifier_sha256, client_copy, archive_copy)
    [run] = replayed["runs"]
    approval = run["approval"]
    if (replayed["native_client_sha256"] != launcher.CLIENT
            or run["image_sha256"] != image["image_sha256"]
            or run["launch_measurements"] != image["pcrs"]
            or approval["offer_receipt"]["policy_sha256"] != launcher.POLICY
            or approval["verifier_sha256"] != expected_verifier_sha256):
        raise ValueError("replayed session differs from the operator-approved native V2 profile")

    return {
        "purpose": PURPOSE,
        "operator_spki_der_sha256": operator_pin,
        "observer_spki_der_sha256": observer_pin,
        "operator_policy_signature_sha256": sha(signature),
        "policy_sha256": launcher.POLICY,
        "client_sha256": launcher.CLIENT,
        "service": service,
        "deployment": deployment,
        "image_evidence_sha256": PROFILE_IMAGE,
        "session": run,
    }


def qualify(observer_signature=None, **inputs):
    with tempfile.TemporaryDirectory(prefix="native-v2-qualification-") as directory:
        work = Path(directory)
        statement = prepare(work, **inputs)
        raw = gate.canonical(statement)
        if observer_signature is None:
            return raw
        signed = work / "witness.json"
        signed.write_bytes(raw)
        signature = read_bounded(observer_signature, SIGNATURE_LIMIT)
        signed.with_name(signed.name + ".sig").write_bytes(signature)
        gate.verify_signature(signed, work / "observer.pub")
        return gate.canonical({
            "operation": "verified_archival_review",
            "observer_signature_sha256": sha(signature),
            "statement_sha256": sha(raw),
            "statement": statement,
        })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for action in ("prepare", "verify"):
        subcommand = commands.add_parser(action)
        for argument in ("client", "policy", "operator-key", "observer-key", "verifier", "archive"):
            subcommand.add_argument("--" + argument, required=True, type=Path)
        for argument in ("expected-operator-spki", "expected-observer-spki", "expected-verifier-sha256"):
            subcommand.add_argument("--" + argument, required=True)
        if action == "verify":
            subcommand.add_argument("--observer-signature", required=True, type=Path)
    arguments = vars(parser.parse_args())
    arguments.pop("command")
    try:
        sys.stdout.buffer.write(qualify(**arguments))
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        parser.exit(1, str(exc) + "\n")
