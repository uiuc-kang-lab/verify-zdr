#!/usr/bin/env python3
"""Compare complete first-record event fields on archived ARM64 and addressed Snow fixtures."""
import argparse
from collections import Counter
from copy import deepcopy
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / "noise-packets"), str(HERE.parent / "model-decoder")]
import check_native_relay as relay
import recording
import stage

PARENTS = {
    "proof/model-decoder/interleaved_peers_evidence.json": "bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6",
    "proof/model-decoder/interleaved_model_answers_evidence.json": "8681cd7165d7f676b5b0b23dc91c13410ae1fc7589c1d33ef8c89ade32b8c5bf",
    "proof/noise-packets/native_relay_evidence.json": "be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee",
    "proof/application-authentication-bound/evidence.json": "94666acd17cc73d95b9cf2eedf9f3d68e332fc55e5e1e6c2183370ea68ed43f8",
}
CALC = runpy.run_path(str(HERE.parent / "application-authentication-bound/evaluate.py"))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest(value):
    return hashlib.sha256(relay.canonical(value).encode()).hexdigest()


def parents():
    for path, expected in PARENTS.items():
        record = ROOT / path
        relay.check_hash(record, expected)
        evidence = json.loads(record.read_bytes())
        for group in ("parents_sha256", "input_sha256", "inputs_sha256"):
            for name, pin in evidence.get(group, {}).items():
                relay.check_hash(ROOT / name, pin)
    return json.loads((relay.HERE / "native_relay_evidence.json").read_bytes())


def schedules():
    for path in (relay.SHORT, relay.MODEL):
        for cpu, cases in json.loads(path.read_bytes())["schedules"].items():
            for case, schedule in cases.items():
                yield cpu, case, schedule


def replay(binary, case, schedule, contexts):
    env = dict(os.environ, FV_PUBLIC_FIXTURE_CONTEXTS="\n".join(ctx.expected_line() for ctx in contexts))
    return subprocess.run([binary, case], input=relay.relay_input(schedule["relay"], case), env=env,
                          capture_output=True, text=True, timeout=30)


def controls(binary, schedule, contexts, native, observed):
    result = []
    for label, rows in (
        ("omit rejected native open", [row for row in observed if row[3] is not None]),
        ("reverse ordered source calls", list(reversed(observed))),
        ("replace selected context", [(1 - i, site, arg, out) for i, site, arg, out in observed]),
    ):
        try:
            recording.compare(schedule, contexts, native, rows, CALC)
        except ValueError as exc:
            recording.require(str(exc) == "native and scheduler record calls differ", label)
        else:
            raise ValueError("undetected change: " + label)
        result.append(label)
    for label, changed, field in (
        ("exchange directional split slots", replace(contexts[0], t1=contexts[0].t2, t2=contexts[0].t1), 4),
        ("substitute one first-flight tag", replace(contexts[0], first=contexts[0].first[:-1] +
                                                 bytes([contexts[0].first[-1] ^ 1])), 2),
    ):
        proc = replay(binary, "cross-response", schedule, [changed, contexts[1]])
        recording.require(proc.returncode != 0 and f"fixture context 0 handshake field {field}" in proc.stderr, label)
        result.append(label)
    altered = deepcopy(schedule)
    delivery = next(row for row in altered["relay"] if row.get("phase") == "request"
                    and row.get("deliver_to") == "original")
    delivery["from"] = "framed"
    try:
        recording.routed_origins(altered, native, contexts)
    except ValueError as exc:
        recording.require(str(exc) == "routed earlier send does not match all receive fields", "different relay sender")
    else:
        raise ValueError("undetected reassignment of native request origin")
    result.append("assign a delivered request to the other sender")
    altered = deepcopy(schedule)
    altered["peers"]["original"]["private_response_hex"] = ""
    try:
        recording.project(altered, contexts)
    except ValueError as exc:
        recording.require("native client open disagrees with returned record" in str(exc), "fabricated release")
    else:
        raise ValueError("undetected fabricated release")
    return result + ["fabricate a private result after rejection"]


def check(work, verus, rustc, cargo):
    prior = parents()
    binary, metadata = relay.build(work, verus, rustc, cargo)
    recording.require(metadata == prior["build"], "different ordinary scheduler build")
    baseline = {}
    for cpu, case, schedule in schedules():
        contexts = [recording.context(case, i) for i in range(2)]
        proc = replay(binary, case, schedule, contexts)
        recording.require(proc.returncode == 0 and not proc.stderr, "ordinary scheduler failed")
        recording.require(relay.replay(binary, case, schedule) == prior["schedules"][cpu][case],
                          "ordinary scheduler differs from frozen relay evidence")
        baseline[cpu, case] = proc.stdout
    stage.observe(work, verus, cargo, relay)

    records, totals = {}, Counter()
    for cpu, case, schedule in schedules():
        contexts = [recording.context(case, i) for i in range(2)]
        proc = replay(binary, case, schedule, contexts)
        recording.require(proc.returncode == 0 and proc.stdout == baseline[cpu, case],
                          "observer changed relay outcome: " + proc.stderr[-1000:])
        observed = recording.game_observations(proc.stderr)
        native = recording.project(schedule, contexts)
        history, completed = recording.compare(schedule, contexts, native, observed, CALC)
        origins = recording.routed_origins(schedule, native, contexts)
        counts = Counter(event["site"] for _, event in history)
        counts.update(routed_earlier_sends=len(origins), record_calls=len(native), rejected_opens=sum(result is None for _, _, _, result in native),
                      completed_model_returns=len(completed))
        totals.update(counts)
        records[cpu + "/" + case] = {
            "counts": counts, "completed_model_returns": completed, "event_fields_sha256": digest(history),
            "routed_origins": origins, "relay_sha256": prior["schedules"][cpu][case]["relay_sha256"],
        }
        if cpu == "max" and case == "cross-response":
            negatives = controls(binary, schedule, contexts, native, observed)
    expected = {"record_calls": 56, "SendI": 14, "SendR": 14, "ReceiveR": 14, "ReceiveI": 10,
                "Receipt": 10, "routed_earlier_sends": 24, "rejected_opens": 4, "completed_model_returns": 2}
    recording.require(totals == expected, "different native authentication corpus")
    inputs = [p for p in HERE.iterdir() if p.suffix in (".rs", ".py", ".md")]
    inputs += [relay.HERE / "check_native_relay.py", relay.HERE / "snow_traffic.rs", relay.VECTORS,
               relay.DECODER / "responder_owner_vectors.py", relay.DECODER / "check_interleaved_peers.py",
               HERE.parent / "application-authentication-bound/evaluate.py",
               *(ROOT / "tee/vendor/snow/src" / file for file in ("handshakestate.rs", "symmetricstate.rs"))]
    return {"schema": 1, "parents_sha256": PARENTS, "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs},
            "native_image_sha256": prior["native_image_sha256"], "schedules": records, "counts": totals,
            "semantic_controls": negatives, "staged_game_sha256": sha(work / "snow_traffic.rs"),
            "event_order": "addressed scheduler replay", "fixture_real_messages": True,
            "complete_native_interleaving_measured": False, "deployment_law_established": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="native-packet-events-") as tmp:
        result = check(Path(tmp), args.verus.resolve(), args.rustc, args.cargo)
    encoded = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.check:
        recording.require(encoded == (HERE / "evidence.json").read_text(), "different native packet-event evidence")
        print("Verified 56 record operations and 62 packet events on seven schedules.")
    else:
        print(encoded, end="")
