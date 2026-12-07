"""Replay an addressed admitted receive and verify a separate original pending observation."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

PROOF = Path(__file__).resolve().parents[1]
TERMINAL = runpy.run_path(str(PROOF / "padded-native-v2-signed-terminal-cut/verify_terminal.py"))
SERIAL, SOURCE, PROJECT, ORIGINAL = (TERMINAL[k] for k in ("SERIAL", "SOURCE", "PROJECT", "ORIGINAL"))
FORMAT = "fv-zdr/native-x86-padded-v2-signed-pending-cut/v1"
TIMING_PURPOSE = "fv-zdr/native-x86-padded-v2-original-pending-receive/v1"
TIMING_LIMIT = 4096


def verify_timing(*, record, custody, timing_evidence, timing_signature, expected_source, observer_key,
                  expected_observer, previous_after):
    if custody is None or custody["binding"] is None or not custody["checks"]:
        raise ValueError("a timed observation requires signed original socket custody")
    PROJECT["canonical_hex"](expected_source, 32)
    base = SERIAL["BASE"]
    raw = base["read_bounded"](timing_evidence, TIMING_LIMIT)
    with tempfile.TemporaryDirectory(prefix="native-v2-pending-review-") as directory:
        work = Path(directory)
        public = work / "observer.pub"
        pin, _ = base["witness"].snapshot_public(observer_key, public)
        if pin != expected_observer:
            raise ValueError("timing observer public key differs from the independently selected SPKI")
        signature_sha256 = SERIAL["signed_snapshot"](work, "original-pending.json", raw, timing_signature, public)

    observed = PROJECT["decode"](raw, TIMING_LIMIT)
    binding = custody["binding"]
    expected = {
        "purpose": TIMING_PURPOSE,
        "statement_sha256": record["statement_sha256"],
        "response_frame_sha256": record["response_frame_sha256"],
        "enrollment": record["enrollment"],
        "request": record["request"],
        "clock": PROJECT["CLOCK"],
        "source_sha256": expected_source,
        "local_fd": binding["local_fd"],
        "local_identity": binding["local_identity"],
        "syscall": "recvfrom",
        "not_returned_through_sample": True,
    }
    sample_fields = {"task", "wrapper_before_ns", "syscall_entry_ns", "pending_sample_ns"}
    if observed.keys() != expected.keys() | sample_fields or SERIAL["GATE"].canonical(
            {name: observed[name] for name in expected}) != SERIAL["GATE"].canonical(expected):
        raise ValueError("timing evidence differs from the authorized original receive")
    task = observed["task"]
    if (type(task) is not dict or task.keys() != {"pid", "tid", "start_ticks"}
            or not all(PROJECT["uint64"](value) and value > 0 for value in task.values())
            or max(task["pid"], task["tid"]) > 0x7fffffff):
        raise ValueError("invalid original observer task")
    wrapper, entry, sample = (observed[name] for name in (
        "wrapper_before_ns", "syscall_entry_ns", "pending_sample_ns"))
    check_before, check_after = custody["checks"][-1][3:]
    if (not all(map(PROJECT["uint64"], (wrapper, entry, sample)))
            or not max(previous_after, custody["enrollment_ns"][1]) <= wrapper
            <= check_before <= check_after <= entry <= sample <= record["sealing_bracket_ns"][0]):
        raise ValueError("pending observation lies outside the original wrapper or stopped prefix")
    request = record["request"]
    return {
        "operation": "verified_original_pending_receive",
        "pending_observation": {
            "address": request["address"], "sample_ns": sample,
            "response": {"request": request, "entry_ns": wrapper, "sample_ns": sample, "returned": None},
        },
        "timing_provenance": {
            "evidence_sha256": base["sha"](raw), "signature_sha256": signature_sha256,
            "source_sha256": expected_source, "task": task,
            "syscall": expected["syscall"], "syscall_entry_ns": entry,
        },
    }


def verified_pending(*, serial_capture, socket_returns, observer_signature, authorized_pending,
                     current_request, current_lane, response_frame, timing_evidence=None,
                     timing_signature=None, expected_timing_source_sha256=None, **inputs):
    if observer_signature is None or authorized_pending is None:
        raise ValueError("the admitted cut requires an independently signed pending nomination")
    timing = (timing_evidence, timing_signature, expected_timing_source_sha256)
    if any(item is None for item in timing) and any(item is not None for item in timing):
        raise ValueError("timing verification requires evidence, signature and independently selected source")
    receipt = json.loads(SERIAL["qualify"](
        serial_capture=serial_capture, socket_returns=socket_returns, observer_signature=observer_signature,
        authorized_pending=authorized_pending, **inputs))
    statement = receipt["statement"]
    signed = statement["stopped_evidence"]
    reached = signed["projection"]
    selected = SOURCE["nomination_fields"](current_request, inputs["address"])
    if (selected is None or selected != reached["admitted_callback"]
            or selected != signed["authorized_pending_request"]
            or reached["ending"] != "stopped" or reached["terminal_callback"] is not None
            or selected["ordinal"] != reached["returned_calls"]):
        raise ValueError("the signed stop names another outstanding receive")

    capture = TERMINAL["signed_input"](serial_capture, SERIAL["SERIAL_LIMIT"], signed["capture_sha256"])
    sockets = TERMINAL["signed_input"](socket_returns, SERIAL["OLD"]["SOCKET_LIMIT"],
                                       signed["socket_returns_sha256"])
    parts = [row["transferred_hex"] for row in capture["serial"]["returned"]]
    stop = reached["stop_bracket_ns"]
    challenge = signed["challenge"]
    cursor = ORIGINAL["replay"](sockets, parts, None if challenge is None else bytes.fromhex(challenge),
                                stop[0], None)
    if (challenge is None or cursor.phase != SOURCE["RESPONSE"] or cursor.sent or cursor.closed
            or cursor.expected() != PROJECT["operation"](selected)):
        raise ValueError("the outstanding callback is outside the reached response receive")
    header, width = SOURCE["HEADER"], SOURCE["RESPONSE_BYTES"]
    frame = SERIAL["BASE"]["read_bounded"](response_frame, header + width)
    prefix = bytes(cursor.header + cursor.body)
    if (len(frame) != header + width or int.from_bytes(frame[:header], "big") != width
            or not frame.startswith(prefix)):
        raise ValueError("the response frame differs from the signed received prefix")
    offset, budget, have = (0, header, len(cursor.header)) if cursor.size is None else (
        header, width, len(cursor.body))
    address = inputs["address"]
    ticket = {"socket": address, "phase": TERMINAL["MODEL_RESPONSE_PHASE"], "offset": offset, "budget": budget}
    lane = {"ticket": ticket, "have": have, "closed": False}
    if not TERMINAL["same_lane"](current_lane, lane) or budget - have != selected["demand"]:
        raise ValueError("the current lane differs from the signed outstanding receive frontier")
    previous_after = sockets["calls"][-1][5]
    custody = reached.get("relay_custody")
    installed = statement["authorized_installation"]
    result = {
        "format": FORMAT,
        "operation": "verified_admitted_receive",
        "statement_sha256": receipt["statement_sha256"],
        "observer_signature_sha256": receipt["observer_signature_sha256"],
        "enrollment": installed["enrollment"],
        "challenge": challenge,
        "request": {"address": address, "ordinal": selected["ordinal"],
                    "call": "RelayReceive", "demand": selected["demand"]},
        "model_lane": lane,
        "reached_prefix_hex": prefix.hex(),
        "response_frame_sha256": SERIAL["BASE"]["sha"](frame),
        "prior_wrapper_after_ns": previous_after,
        "relay_precheck_bracket_ns": None if custody is None else custody["checks"][-1][3:],
        "sealing_bracket_ns": stop,
        "pending_observation": None,
    }
    if timing_evidence is not None:
        result.update(verify_timing(
            record=result, custody=custody, timing_evidence=timing_evidence, timing_signature=timing_signature,
            expected_source=expected_timing_source_sha256, observer_key=inputs["observer_key"],
            expected_observer=installed["observer_spki_der_sha256"], previous_after=previous_after))
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "policy", "operator-key", "observer-key", "installation-signature",
                  "observer-signature", "socket-returns", "serial-capture", "authorized-pending",
                  "response-frame", "current-request", "current-lane", "output"):
        cli.add_argument("--" + field, required=True, type=Path)
    for field in ("expected-operator-spki", "expected-observer-spki", "launch-id", "challenge"):
        cli.add_argument("--" + field, required=True)
    cli.add_argument("--address", required=True, type=int)
    cli.add_argument("--port", required=True, type=int)
    cli.add_argument("--relay-pid", type=int)
    cli.add_argument("--relay-start-ticks", type=int)
    cli.add_argument("--enclave-cid", type=int)
    cli.add_argument("--timing-evidence", type=Path)
    cli.add_argument("--timing-signature", type=Path)
    cli.add_argument("--expected-timing-source-sha256")
    arguments = vars(cli.parse_args())
    output = arguments.pop("output")
    try:
        for field in ("current_request", "current_lane"):
            raw = SERIAL["BASE"]["read_bounded"](arguments[field], 512)
            arguments[field] = PROJECT["decode"](raw, 512)
        result = verified_pending(**arguments)
        SERIAL["OLD"]["write_protected"](output, SERIAL["GATE"].canonical(result))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        cli.exit(1, str(error) + "\n")
