"""Match an independently signed serial receive failure to the reached model lane."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
QUALIFIER = PROOF / "padded-native-v2-serial-qualification/qualify.py"
SERIAL = runpy.run_path(str(QUALIFIER))
SOURCE = runpy.run_path(str(SERIAL["RETURN_PROJECTION"]))
PROJECT = SOURCE["SERIAL"]
ORIGINAL = SOURCE["ORIGINAL"]
FORMAT = "fv-zdr/native-x86-padded-v2-signed-terminal-cut/v1"
MODEL_RESPONSE_PHASE = 4


def same_lane(current, expected):
    return (type(current) is dict and current.keys() == expected.keys()
            and type(current["have"]) is int and current["closed"] is False
            and type(current["ticket"]) is dict and current["ticket"].keys() == expected["ticket"].keys()
            and all(type(value) is int for value in current["ticket"].values()) and current == expected)


def signed_input(path, size, pin):
    raw = SERIAL["BASE"]["read_bounded"](path, size)
    if SERIAL["BASE"]["sha"](raw) != pin:
        raise ValueError("selected capture bytes changed after signature verification")
    return PROJECT["decode"](raw, size)


def verified_terminal(*, serial_capture, socket_returns, observer_signature, current_request, current_lane, **inputs):
    if observer_signature is None:
        raise ValueError("the terminal cut requires independent observer endorsement")
    receipt = json.loads(SERIAL["qualify"](serial_capture=serial_capture, socket_returns=socket_returns,
                                          observer_signature=observer_signature, **inputs))
    signed = receipt["statement"]["stopped_evidence"]
    reached = signed["projection"]
    callback = reached["terminal_callback"]
    selected = SOURCE["nomination_fields"](current_request, inputs["address"])
    if (callback is None or selected is None or reached["ending"] not in PROJECT["FAILURES"]
            or callback != {**selected, "ending": reached["ending"]}):
        raise ValueError("the signed stop names another terminal receive")
    committed = reached["returned_calls"]
    capture = signed_input(serial_capture, SERIAL["SERIAL_LIMIT"], signed["capture_sha256"])
    sockets = signed_input(socket_returns, SERIAL["OLD"]["SOCKET_LIMIT"], signed["socket_returns_sha256"])
    parts = [row["transferred_hex"] for row in capture["serial"]["returned"][:committed]]
    challenge = signed["challenge"]
    cursor = ORIGINAL["replay"](sockets, parts, bytes.fromhex(challenge), reached["stop_bracket_ns"][0], None)
    if cursor.phase != SOURCE["RESPONSE"] or cursor.sent or cursor.expected() != PROJECT["operation"](selected):
        raise ValueError("the terminal callback is outside the reached response receive")
    offset, budget, have = (0, SOURCE["HEADER"], len(cursor.header)) if cursor.size is None else (
        SOURCE["HEADER"], SOURCE["RESPONSE_BYTES"], len(cursor.body))
    ticket = {"socket": inputs["address"], "phase": MODEL_RESPONSE_PHASE, "offset": offset, "budget": budget}
    lane = {"ticket": ticket, "have": have, "closed": False}
    if not same_lane(current_lane, lane) or budget - have != selected["demand"]:
        raise ValueError("the current lane differs from the signed failed receive frontier")
    return {
        "format": FORMAT,
        "operation": "verified_terminal_receive_shape",
        "statement_sha256": receipt["statement_sha256"],
        "observer_signature_sha256": receipt["observer_signature_sha256"],
        "enrollment": receipt["statement"]["authorized_installation"]["enrollment"],
        "request": {"address": inputs["address"], "ordinal": selected["ordinal"],
                    "call": "RelayReceive", "demand": selected["demand"]},
        "model_lane": lane,
        "reached_prefix_hex": bytes(cursor.header + cursor.body).hex(),
        "terminal": reached["ending"],
        "visibility": "requires_independent_qualification",
        "sealing_bracket_ns": reached["stop_bracket_ns"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "policy", "operator-key", "observer-key", "installation-signature",
                  "observer-signature", "socket-returns", "serial-capture", "current-request", "current-lane", "output"):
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
        verified = verified_terminal(**arguments)
        SERIAL["OLD"]["write_protected"](output, SERIAL["GATE"].canonical(verified))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
