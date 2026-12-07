#!/usr/bin/env python3
"""Replay the released client, returning service and per-connection relay as one crate."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGE = runpy.run_path(str(HERE / "stage.py"))
EXCHANGE, RELAY = STAGE["EXCHANGE"], STAGE["RELAY"]
RUNTIME = HERE.parent / "receipt-interruption-replay"
RUNNER = runpy.run_path(str(HERE.parent / "offer-qualification/check.py"))
CONTROLS = (
    ("release after two inbound frames", "reach", "third", "client_frames.len()==3", "client_frames.len()==2"),
    ("associate client reads with the request direction", "relayed_handler_output", "released",
     "c.received.skip(c.rx.len() as int)==relay::delta(t,w.id,false,false",
     "c.received.skip(c.rx.len() as int)==relay::delta(t,w.id,true,false"),
    ("accept a short receipt as a successful return", "relayed_handler_output", "handler",
     "(result is Ok) == (wire.len()==36 && client==server)",
     "(result is Ok) == (wire.len()<=36 && client==server)"),
    ("give both releases the same socket interval", "occurrence", "distinct",
     "x.id!=y.id || x.end<=y.start", "x.id!=y.id || x.start<=y.start"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(lib):
    return {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob("*.rs"))}


def qualify(verus, work):
    lib = STAGE["stage"](work / "verification")
    reference = json.loads((HERE.parent / "owned-noise-exchange/evidence.json").read_bytes())
    tools = {name: sha(verus.parent / name) for name in reference["tools_sha256"]}
    if tools != reference["tools_sha256"]:
        raise ValueError("unexpected proof tools")
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "60", "--triggers-mode", "silent"]
    count = RUNNER["strict"]([*flags, "--no-cheating", lib], work)
    controls = {}
    for label, module, function, old, new in CONTROLS:
        path = lib.with_name(module + ".rs")
        source = path.read_text()
        path.write_text(RUNNER["once"](source, old, new))
        try:
            status, log = RUNNER["capture"]([*flags, "--verify-only-module", module,
                                             "--verify-function", "*" + function, lib], work, ok=False)
        finally:
            path.write_text(source)
        errors = re.findall(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", log, re.M)
        if (not status or not errors or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|resource limit|timed out|timeout|error\[E", log, re.I)):
            raise ValueError("unexpected mutation result for " + label + "\n" + log)
        controls[label] = {"theorem": module + "::" + function, "errors": sorted(set(errors))}
    return {"strict_verus_obligations": count, "tools_sha256": tools, "semantic_controls": controls,
            "staged_modules_sha256": tree(lib)}


def freeze(qualified, work):
    pins = json.loads((HERE / "parents.json").read_bytes())
    receipts = {}
    for parent in (EXCHANGE, RELAY, RUNTIME):
        path = parent / "evidence.json"
        if sha(path) != pins[str(path.relative_to(ROOT))]:
            raise ValueError("changed parent " + parent.name)
        data = json.loads(path.read_bytes())
        for group in ("inputs_sha256", "parents_sha256"):
            for file, digest in data.get(group, {}).items():
                if sha(ROOT / file) != digest:
                    raise ValueError("changed input " + file)
        receipts[parent] = data
    if len(pins) != len(receipts):
        raise ValueError("unexpected parent list")
    lib = runpy.run_path(str(EXCHANGE / "stage.py"))["stage"](work / "canonical")
    if tree(lib) != receipts[EXCHANGE]["staged_modules_sha256"]:
        raise ValueError("different interrupted-exchange stage")
    STAGE["extend"](lib)
    staged = tree(lib)
    if (staged != qualified["staged_modules_sha256"]
            or staged["multiplexed_session_relay.rs"] != receipts[RELAY]["staged_modules_sha256"]["multiplexed_session_relay.rs"]
            or qualified["tools_sha256"] != receipts[RELAY]["tools_sha256"]
            or qualified["tools_sha256"] != receipts[EXCHANGE]["tools_sha256"]):
        raise ValueError("qualified crate differs from source parents")
    cuts = []
    for row in receipts[RUNTIME]["model_runs"]:
        n = row["service_receipt_bytes_read"]
        if (not row["client_return_before_receipt_forward"] or not row["client_receipt_flushed"]
                or n != row["forwarded_receipt_bytes"] or not 0 <= n <= 36
                or (n == 36) != row["service_returned_success"] or int(n < 36) != row["service_eof_reads"]):
            raise ValueError("model replay differs from the scoped receipt classification")
        cuts.append(n)
    if cuts != [0, 17, 36]:
        raise ValueError("missing model cut")
    sources = [p for p in HERE.iterdir() if p.suffix in {".md", ".rs", ".py"} or p.name == "parents.json"]
    sources += [parent / "stage.py" for parent in (EXCHANGE, RELAY)]
    sources += [HERE.parent / "offer-qualification/check.py", HERE.parent / "noise-packets/check_executable_observer.py"]
    return {**qualified, "schema": 1, "parents_sha256": pins,
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in sources},
            "theorems": ["relayed_handler_output::released", "relayed_handler_output::handler",
                         "relayed_handler_output::distinct_releases"],
            "service_producer": "interrupted_service_response::serve", "client_producer": "owned_duplex_session::authorize",
            "service_event_count_premise": False, "service_success_premise": False,
            "returns_classified_by_receipt_count_and_digest": True, "unique_in_window_write_for_terminal_read": True,
            "requires_connection_association": True, "requires_concrete_handshake_and_provider_binding": True,
            "development_model_receipt_bytes_consumed": cuts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="relayed-handler-output-") as temp:
        work = Path(temp)
        encoded = json.dumps(freeze(qualify(args.verus.resolve(), work), work), sort_keys=True, indent=2) + "\n"
    if args.check and encoded != (HERE / "evidence.json").read_text():
        raise SystemExit("different relayed handler proof receipt")
    print(encoded, end="")
