"""Reconstruct VM2's recorded socket outcomes and run both mutation controls."""

import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESPONSE_BODY = 61470
FRAME_SIZE = RESPONSE_BODY + 4
CUTS = (3, 4, FRAME_SIZE - 1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hex_field(value):
    raw = bytes.fromhex(value)
    require(raw.hex() == value, "invalid hex encoding")
    return raw


def verify_capture(capture):
    cases = capture["cases"]
    require(isinstance(cases, list) and len(cases) == 6, "expected six cases")
    seen = set()
    challenges = set()
    for case in cases:
        victim, cut = case["interrupted"], case["cut"]
        require(type(victim) is int and victim in (0, 1), "invalid interrupted worker")
        require(type(cut) is int and cut in CUTS, "invalid cutoff")
        require((victim, cut) not in seen, "duplicate case")
        seen.add((victim, cut))
        survivor = 1 - victim
        workers = case["workers"]
        require(isinstance(workers, list) and len(workers) == 2, "expected two worker streams")
        counts = []
        for worker, stream in enumerate(workers):
            require(type(stream["worker"]) is int and stream["worker"] == worker, "wrong stream owner")
            challenge = hex_field(stream["challenge_hex"])
            require(len(challenge) == 32 and challenge not in challenges, "invalid or reused challenge")
            challenges.add(challenge)
            frame = hex_field(stream["response_hex"])
            require(len(frame) == FRAME_SIZE and int.from_bytes(frame[:4], "big") == RESPONSE_BODY,
                    "wrong response framing")
            received = hex_field(stream["received_hex"])
            expected_count = cut if worker == victim else FRAME_SIZE
            require(received == frame[:expected_count], "wrong received response prefix")
            counts.append(len(received))

            expected_receipt = b""
            expected_records = []
            if worker == survivor:
                expected_receipt = (32).to_bytes(4, "big") + hashlib.sha256(frame[4:]).digest()
                record = b"\x02" + bytes(9) + f"approved private result {worker}".encode()
                expected_records = [record.hex()]
            require(hex_field(stream["receipt_hex"]) == expected_receipt, "wrong client receipt or owner")
            require(hex_field(stream["confirmed_receipt_hex"]) == expected_receipt, "wrong service receipt")
            require(stream["confirmed"] is (True if worker == survivor else None),
                    "wrong service confirmation outcome")
            require(stream["private_records_hex"] == expected_records, "wrong private delivery or count")
            expected_stage = "ResponseReadStopped" if worker == victim else "Released"
            require(stream["stage"] == expected_stage, "wrong client outcome")
            require(stream["retry_refused"] is True, "consumed worker route accepted twice")
        require(workers[0]["response_hex"] != workers[1]["response_hex"], "worker responses coincide")
        expected_events = [
            {"op": "enroll", "worker": i, "context": 71 + i, "attempt": 13 + i, "local_socket": 0}
            for i in (0, 1)
        ]
        expected_events.extend({"op": "read_pending", "worker": i} for i in (0, 1))
        for i in (victim, survivor):
            expected_events.append({"op": "read_returned", "worker": i, "received": counts[i],
                                    "complete": counts[i] == FRAME_SIZE})
        expected_events.extend({"op": op, "worker": survivor} for op in ("receive", "confirm"))
        # JSON comparison distinguishes integer worker IDs and byte counts from booleans.
        require(json.dumps(case["events"], sort_keys=True) == json.dumps(expected_events, sort_keys=True),
                "wrong addressed events, counts, or return order")


def verify_report(report):
    from pins import SOURCE_COMMIT, input_paths

    require(report["source_commit"] == SOURCE_COMMIT, "wrong tested base commit")
    pins = report["inputs_sha256"]
    paths = list(input_paths())
    expected = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
    require(pins == expected, "fixture input hashes differ from checkout")
    verify_capture(report["capture"])


def verify_negative_controls(capture):
    for problem in ("wrong received response prefix", "wrong client receipt or owner"):
        altered = deepcopy(capture)
        case = altered["cases"][0]
        victim = case["workers"][case["interrupted"]]
        survivor = case["workers"][1 - case["interrupted"]]
        if problem == "wrong received response prefix":
            prefix = bytearray.fromhex(victim["received_hex"])
            prefix[-1] ^= 1
            victim["received_hex"] = prefix.hex()
        else:
            victim["receipt_hex"], survivor["receipt_hex"] = survivor["receipt_hex"], victim["receipt_hex"]
        try:
            verify_capture(altered)
        except ValueError as exc:
            if str(exc) == problem:
                continue
            raise
        raise ValueError(f"negative control accepted: {problem}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path, nargs="?", default=HERE / "evidence.json")
    args = parser.parse_args()
    try:
        report = json.loads(args.evidence.read_bytes())
        verify_report(report)
        verify_negative_controls(report["capture"])
    except (KeyError, OSError, TypeError, ValueError) as exc:
        parser.exit(1, f"audit failed: {exc}\n")
    print("Verified six cases, six interrupted prefixes, six private deliveries and six service confirmations.")
    print("Rejected both mutations (corrupted prefix and misattributed receipt).")
