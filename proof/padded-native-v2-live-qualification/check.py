"""Bind a trusted collector journal to the independently endorsed native session."""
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
PURPOSE = "fv-zdr/native-x86-padded-v2-collector-review/v1"
SCHEMA = "fv-zdr/native-x86-padded-v2-collector-ingress/v1"
JOURNAL_LIMIT = 8192
PROFILE_FILES = (
    "padded-native-v2-live-events/collector.py",
    "padded-native-v2-live-events/linux.py",
    "padded-native-v2-event-source/event_source.py",
    "padded-native-v2-event-ingress/ingress.py",
    "padded-native-v2-live-qualification/record.py",
)


def profile_digests():
    return {name: BASE["sha"]((PROOF / name).read_bytes()) for name in PROFILE_FILES}


def no_duplicates(pairs):
    obj = {}
    for field, value in pairs:
        if field in obj:
            raise ValueError("duplicate event journal field")
        obj[field] = value
    return obj


def uint64(value):
    return type(value) is int and 0 <= value < 1 << 64


def check_observations(journal, run, windows, address):
    fields = {"schema", "platform", "launch_id", "challenge", "socket_returns_sha256",
              "profile_sha256", "clock", "address", "observations"}
    if not isinstance(journal, dict) or journal.keys() != fields:
        raise ValueError("invalid collector journal fields")
    if (journal["schema"] != SCHEMA or journal["platform"] != "linux-x86_64"
            or journal["clock"] != "original-observer-monotonic-elapsed-ns"
            or journal["profile_sha256"] != profile_digests()):
        raise ValueError("collector journal selects another source or clock")
    if (journal["launch_id"] != run["launch_id"]
            or journal["challenge"] != run["approval"]["offer_receipt"]["challenge"]
            or journal["socket_returns_sha256"] != run["archive_sha256"]["socket-returns.json"]
            or not uint64(journal["address"]) or journal["address"] != address):
        raise ValueError("collector journal belongs to another enrollment")

    rows = journal["observations"]
    if type(rows) is not list or len(rows) != 2 or any(type(r) is not dict for r in rows):
        raise ValueError("the successful fixture requires the two ingress observations")
    prompt, completion = rows
    if (prompt.keys() != {"event", "address", "accepted", "received_ns"}
            or prompt["event"] != "prompt" or prompt["accepted"] is not True
            or completion.keys() != {"event", "address", "received_ns"}
            or completion["event"] != "local_completion"):
        raise ValueError("expected accepted prompt and separate local completion")
    if any(not uint64(row["address"]) or row["address"] != address for row in rows):
        raise ValueError("ingress observation for another session")
    p, c = (row["received_ns"] for row in rows)
    if (not uint64(p) or not uint64(c) or p > c
            or p < windows["prompt_ns"][0] or c < windows["response_send_entry_ns"]):
        raise ValueError("ingress sample precedes its causal lower bound")

    # An ingress return can be late. It only gives a new upper bound on the
    # earlier native cut. In particular it is never substituted for that cut.
    pl, ph = windows["prompt_ns"]
    cl = windows["response_send_entry_ns"]
    return {"prompt_ns": [pl, min(ph, p)], "local_completion_ns": [cl, c]}


def socket_windows(archive, run):
    bracket = runpy.run_path(str(PROOF / "padded-native-v2-event-brackets/check.py"))

    def pin(path, digest):
        if BASE["sha"](path.read_bytes()) != digest:
            raise ValueError("trusted socket archive changed")

    windows = bracket["windows"](archive, run, pin, False)
    raw = json.loads((archive / "socket-returns.json").read_bytes())
    frames = bracket["replay_returns"].frames((archive / "public-frames.bin").read_bytes())
    checked = bracket["observer_tcp_returns"].replay(raw, frames)
    offset = 0
    for phase in checked["phases"]:
        offset += sum(len(phase[field]) for field in
                      ("header_recv_returns", "payload_recv_returns", "frame_send_returns"))
        if phase["phase"] == "response" and phase["frame_send_returns"]:
            return {**windows, "response_send_entry_ns": raw["calls"][offset - 1][4]}
    raise ValueError("missing final response forwarding call")


def prepare(work, *, event_journal, address, **inputs):
    if not uint64(address):
        raise ValueError("invalid enrolled address")
    archival = BASE["prepare"](work, **inputs)
    raw = BASE["read_bounded"](event_journal, JOURNAL_LIMIT)
    journal = json.loads(raw, object_pairs_hook=no_duplicates)
    session = archival["session"]
    bounds = check_observations(journal, session, socket_windows(work / "session", session), address)
    return {
        "purpose": PURPOSE,
        "archival_session": archival,
        "trusted_ingress": journal,
        "event_journal_sha256": BASE["sha"](raw),
        "causal_event_bounds": bounds,
    }


def qualify(observer_signature=None, **inputs):
    with tempfile.TemporaryDirectory(prefix="native-v2-live-qualification-") as directory:
        work = Path(directory)
        statement = prepare(work, **inputs)
        payload = BASE["gate"].canonical(statement)
        if observer_signature is None:
            return payload
        path = work / "collector-witness.json"
        path.write_bytes(payload)
        signature = BASE["read_bounded"](observer_signature, BASE["SIGNATURE_LIMIT"])
        path.with_suffix(".json.sig").write_bytes(signature)
        BASE["gate"].verify_signature(path, work / "observer.pub")
        return BASE["gate"].canonical({
            "operation": "verified_protected_collector_review",
            "observer_signature_sha256": BASE["sha"](signature),
            "statement_sha256": BASE["sha"](payload),
            "statement": statement,
        })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parsers = parser.add_subparsers(dest="command", required=True)
    for command in ("prepare", "verify"):
        sub = parsers.add_parser(command)
        for field in ("client", "policy", "operator-key", "observer-key", "verifier", "archive", "event-journal"):
            sub.add_argument("--" + field, type=Path, required=True)
        for field in ("expected-operator-spki", "expected-observer-spki", "expected-verifier-sha256"):
            sub.add_argument("--" + field, required=True)
        sub.add_argument("--address", type=int, required=True)
        sub.add_argument("--output", type=Path, required=True, help="new protected output file")
        if command == "verify":
            sub.add_argument("--observer-signature", type=Path, required=True)
    args = vars(parser.parse_args())
    args.pop("command")
    output = args.pop("output")
    try:
        result = qualify(**args)
        fd = os.open(output, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "wb") as destination:
            destination.write(result)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
        parser.exit(1, str(exc) + "\n")
