"""Bind an independently endorsed serial return to the current typed receive."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

PROOF = Path(__file__).resolve().parents[1]
QUALIFIER = PROOF / "padded-native-v2-serial-qualification/qualify.py"
SERIAL = runpy.run_path(str(QUALIFIER))
SOURCE = runpy.run_path(str(SERIAL["RETURN_PROJECTION"]))
FORMAT = "fv-zdr/native-x86-padded-v2-signed-return-cut/v1"


def verified_cut(*, current_request, current_lane, observer_signature, authorized_return,
                 response_frame, **inputs):
    """Replay both signatures before adapting the exact original response row."""
    if observer_signature is None or authorized_return is None or response_frame is None:
        raise ValueError("the current return requires an independent signed nomination and frame")
    receipt = json.loads(SERIAL["qualify"](
        observer_signature=observer_signature, authorized_return=authorized_return,
        response_frame=response_frame, **inputs))
    evidence = receipt["statement"]["stopped_evidence"]
    result = evidence["returned_response"]
    geometry = result["geometry"]
    signed_request = evidence["authorized_return_request"]
    raw = SOURCE["nomination_fields"](current_request, inputs["address"])
    if raw is None or current_request != signed_request:
        raise ValueError("the current action names another original receive")
    ticket = geometry["ticket"]
    position = geometry["before_have"]
    expected_lane = {"ticket": ticket, "have": position, "closed": False}
    if (type(current_lane) is not dict or current_lane.keys() != expected_lane.keys()
            or type(current_lane["have"]) is not int or current_lane["closed"] is not False
            or type(current_lane["ticket"]) is not dict or current_lane["ticket"].keys() != ticket.keys()
            or any(type(value) is not int for value in current_lane["ticket"].values())
            or current_lane != expected_lane):
        raise ValueError("the current lane differs from the reached signed cursor")

    observed = result["observation"]
    response = {
        "request": {"address": observed["address"], "ordinal": observed["ordinal"],
                    "call": "RelayReceive", "demand": observed["demand"]},
        "entry_ns": observed["entry_ns"], "sample_ns": observed["sample_ns"],
        "returned": observed["returned"],
    }
    return {
        "format": FORMAT,
        "operation": "verified_committed_return_cut",
        "statement_sha256": receipt["statement_sha256"],
        "observer_signature_sha256": receipt["observer_signature_sha256"],
        "enrollment": receipt["statement"]["authorized_installation"]["enrollment"],
        "challenge": evidence["challenge"],
        "response_frame_sha256": evidence["response_frame_sha256"],
        "stopped": {"address": response["request"]["address"], "sample_ns": response["sample_ns"],
                    "response": response},
        "sample_origin": result["sample_origin"],
        "sealing_bracket_ns": result["stop_bracket_ns"],
        "model_lane": {"before": expected_lane, "after": {"ticket": ticket, "have": geometry["after_have"],
                                                         "closed": geometry["closed"]}},
        "physical": {"cut": geometry["cut"], "demand": geometry["demand"],
                     "kind": geometry["result"], "count": geometry["returned_count"],
                     "bytes": observed["returned"]["bytes"]},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "policy", "operator-key", "observer-key", "installation-signature",
                  "observer-signature", "socket-returns", "serial-capture", "authorized-return",
                  "response-frame", "current-request", "current-lane", "output"):
        parser.add_argument("--" + field, required=True, type=Path)
    for field in ("expected-operator-spki", "expected-observer-spki", "launch-id", "challenge"):
        parser.add_argument("--" + field, required=True)
    parser.add_argument("--address", required=True, type=int)
    parser.add_argument("--port", required=True, type=int)
    parser.add_argument("--relay-pid", type=int)
    parser.add_argument("--relay-start-ticks", type=int)
    parser.add_argument("--enclave-cid", type=int)
    arguments = vars(parser.parse_args())
    output = arguments.pop("output")
    try:
        for name in ("current_request", "current_lane"):
            raw = SERIAL["BASE"]["read_bounded"](arguments[name], 512)
            arguments[name] = json.loads(raw, object_pairs_hook=SERIAL["STOP"]["object_fields"])
        record = verified_cut(**arguments)
        SERIAL["OLD"]["write_protected"](output, SERIAL["GATE"].canonical(record))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
