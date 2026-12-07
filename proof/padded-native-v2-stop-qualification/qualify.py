"""Verify an independent protected endorsement of a native V2 stopped prefix."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
BASE = runpy.run_path(str(PROOF / "padded-native-v2-qualification/check.py"))
STOP = runpy.run_path(str(PROOF / "padded-native-v2-stop-capture/verify.py"))
PURPOSE = "fv-zdr/native-x86-padded-v2-protected-stop-review/v1"
SOCKET_LIMIT = 160 * STOP["MAX_CALLS"] + 8192
JOURNAL_LIMIT = SOCKET_LIMIT + 4 * STOP["MAX_CAPTURE"]


def prepare(work, *, client, policy, operator_key, observer_key, expected_operator_spki,
            expected_observer_spki, socket_returns, event_journal, address, launch_id, challenge=None):
    bounded = BASE["read_bounded"]
    sha = BASE["sha"]
    snapshot = BASE["witness"].snapshot_public
    launcher = BASE["launcher"]
    operator = work / "operator.pub"
    observer = work / "observer.pub"
    operator_pin, operator_identity = snapshot(operator_key, operator)
    observer_pin, observer_identity = snapshot(observer_key, observer)
    if operator_pin != expected_operator_spki or observer_pin != expected_observer_spki:
        raise ValueError("public key differs from the independently selected SPKI")
    if operator_identity == observer_identity:
        raise ValueError("operator and observer have the same signing components")

    policy_copy = work / "policy.json"
    policy_copy.write_bytes(bounded(policy, BASE["POLICY_BYTES"]))
    operator_signature = bounded(policy.with_name(policy.name + ".sig"), BASE["SIGNATURE_LIMIT"])
    policy_copy.with_suffix(".json.sig").write_bytes(operator_signature)
    approved = BASE["gate"].verify_signature(policy_copy, operator)
    if sha(approved) != launcher.POLICY:
        raise ValueError("policy outside the selected native V2 profile")
    image, service, deployment = BASE["selected_service"](approved)
    binary = bounded(client, launcher.CLIENT_BYTES)
    if len(binary) != launcher.CLIENT_BYTES or sha(binary) != launcher.CLIENT:
        raise ValueError("client outside the selected native V2 profile")

    sockets = bounded(socket_returns, SOCKET_LIMIT)
    stopped = bounded(event_journal, JOURNAL_LIMIT)
    replay = STOP["verify"](sockets, stopped, address=address, launch_id=launch_id, challenge=challenge)
    journal = json.loads(stopped, object_pairs_hook=STOP["object_fields"])
    return {
        "purpose": PURPOSE,
        "operator_spki_der_sha256": operator_pin,
        "observer_spki_der_sha256": observer_pin,
        "operator_policy_signature_sha256": sha(operator_signature),
        "policy_sha256": launcher.POLICY,
        "client_sha256": launcher.CLIENT,
        "service": service,
        "deployment": deployment,
        "image_evidence_sha256": BASE["PROFILE_IMAGE"],
        "selected_image_sha256": image["image_sha256"],
        "enrollment": {"address": address, "launch_id": launch_id, "challenge": challenge},
        "stopped_evidence": {
            "socket_returns_sha256": sha(sockets),
            "event_journal_sha256": sha(stopped),
            "profile_sha256": journal["profile_sha256"],
            "clock": journal["clock"],
            "stop_ns": journal["stop_ns"],
            "reach": replay,
        },
    }


def qualify(observer_signature=None, **inputs):
    with tempfile.TemporaryDirectory(prefix="native-v2-stop-qualification-") as directory:
        work = Path(directory)
        statement = prepare(work, **inputs)
        gate = BASE["gate"]
        payload = gate.canonical(statement)
        if observer_signature is None:
            return payload
        path = work / "stop-witness.json"
        path.write_bytes(payload)
        signature = BASE["read_bounded"](observer_signature, BASE["SIGNATURE_LIMIT"])
        path.with_suffix(".json.sig").write_bytes(signature)
        gate.verify_signature(path, work / "observer.pub")
        return gate.canonical({
            "operation": "verified_protected_stop_review",
            "observer_signature_sha256": BASE["sha"](signature),
            "statement_sha256": BASE["sha"](payload),
            "statement": statement,
        })


def write_protected(output, payload):
    fd = os.open(output, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as destination:
        destination.write(payload)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    for action in ("prepare", "verify"):
        sub = commands.add_parser(action)
        for field in ("client", "policy", "operator-key", "observer-key", "socket-returns",
                      "event-journal", "output"):
            sub.add_argument("--" + field, required=True, type=Path)
        for field in ("expected-operator-spki", "expected-observer-spki", "launch-id"):
            sub.add_argument("--" + field, required=True)
        sub.add_argument("--address", required=True, type=int)
        sub.add_argument("--challenge", help="the enrolled challenge when reached in full")
        if action == "verify":
            sub.add_argument("--observer-signature", required=True, type=Path)
    arguments = vars(cli.parse_args())
    arguments.pop("command")
    output = arguments.pop("output")
    try:
        write_protected(output, qualify(**arguments))
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        cli.exit(1, str(error) + "\n")
