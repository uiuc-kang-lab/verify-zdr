#!/usr/bin/env python3
"""Verify the authenticated first-record alternatives on the two captured endpoints."""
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
PARENT = STAGE["PARENT"]
PARENT_SHA = "997c5e1508d91befa11cf3c8288979b599010e59c5c9780e62459f224a2e7468"
BASE = runpy.run_path(str(PARENT / "check.py"))
RUN = BASE["RUNNER"]
MUTATIONS = (
    ("interpret the open on the emitted request instead of the received response", "authorized",
     "traffic::receiving(h.send,h.encrypted_response)", "traffic::receiving(h.send,h.encrypted_request)"),
    ("demand a response emission to account for the client open", "authorized",
     "opened(client.inbound) && Some(client.inbound.ciphertext) != response(s)",
     "response(s).is_some() && opened(client.inbound) && Some(client.inbound.ciphertext) != response(s)"),
    ("discard a divergent service request when the response bytes match", "authorized",
     "|| (reached && opened(peer.inbound) && peer.inbound.ciphertext != client.outbound.ciphertext)", "|| false"),
    ("detach the client receive key from the honest pair", "authorized",
     "local(c.history().send,pair.client())",
     "c.history().send.send_key() == pair.client().send_key()"),
    ("compare a service witness without its actual read history", "same_attempt",
     "service::linked::<P,H>(b,s.data()),",
     "service::sealed::<P,H>(b.exchange,&s.data().before,&s.data().after,s.data().maximum),"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parent():
    receipt = PARENT / "evidence.json"
    if sha(receipt) != PARENT_SHA:
        raise ValueError("different interrupted endpoint proof")
    data = json.loads(receipt.read_bytes())
    for name, pin in (data["inputs_sha256"] | data["parents_sha256"]).items():
        if sha(ROOT / name) != pin:
            raise ValueError("different parent source " + name)
    return data


def stage(work):
    return STAGE["stage"](work)


def source(work):
    data = parent()
    lib = BASE["stage"](work)
    before = BASE["tree"](lib)
    if before != data["staged_modules_sha256"]:
        raise ValueError("different complete parent stage")
    pair = lib.with_name("source_transport_handoff.rs")
    original_pair, original_lib = pair.read_text(), lib.read_text()
    STAGE["extend"](lib)
    after = BASE["tree"](lib)
    added = "active_record_exchange.rs"
    if set(after) != set(before) | {added} or after[added] != sha(HERE / "exchange.rs"):
        raise ValueError("different extension inventory")
    changed = {name for name in before if before[name] != after[name]}
    if changed != {"source_transport_handoff.rs", "lib.rs"}:
        raise ValueError("different monitored client or original service source")
    if pair.read_text() != original_pair + "\n" + (HERE / "pair.rs").read_text():
        raise ValueError("different paired-channel accessor")
    if lib.read_text() != original_lib + "\n#[cfg(verus_keep_ghost)] pub mod active_record_exchange;\n":
        raise ValueError("different crate registration")
    return lib, after


def flags(verus):
    pins = parent()["tools_sha256"]
    if any(sha(verus.parent / name) != digest for name, digest in pins.items()):
        raise ValueError("different verifier")
    return [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "60", "--triggers-mode", "silent"]


def controls(lib, work, command):
    results = {}
    module = "active_record_exchange"
    path = lib.with_name(module + ".rs")
    original = path.read_text()
    for label, target, old, new in MUTATIONS:
        path.write_text(RUN["once"](original, old, new))
        try:
            status, log = RUN["capture"]([*command, "--verify-only-module", module,
                                          "--verify-function", "*" + target, lib], work, ok=False)
        finally:
            path.write_text(original)
        errors = sorted(set(re.findall(
            r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", log, re.M)))
        rejected = re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
        incidental = re.search(r"rlimit|resource limit|timed out|timeout|error\[E", log, re.I)
        if not status or not errors or not rejected or incidental or module + ".rs:" not in log:
            raise ValueError("unexpected semantic control: " + label + "\n" + log)
        results[label] = {"function": module + "::" + target, "diagnostics": errors}
    return results


def receipt(count, stage_hashes, rejected):
    inputs = list(p for p in HERE.iterdir() if p.suffix in {".rs", ".py", ".md"})
    inputs += [PARENT / "stage.py", PARENT / "check.py", HERE.parent / "noise-packets/check_executable_observer.py"]
    return {"schema": 1, "parents_sha256": {str((PARENT / "evidence.json").relative_to(ROOT)): PARENT_SHA},
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs}, "tools_sha256": parent()["tools_sha256"],
            "strict_verus_obligations": count, "verus_threads": 1, "staged_modules_sha256": stage_hashes,
            "semantic_controls": rejected,
            "producer": {"client": "owned_duplex_session::authorize", "service": "interrupted_service_response::serve"},
            "theorem": "active_record_exchange::authorized", "exact_pair_theorem": "active_record_exchange::exact",
            "result": "active_record_exchange::result", "service_witness_unique": "active_record_exchange::same_attempt",
            "numerical_open": "active_record_exchange::raw_open", "numerical_seal": "traffic::seal",
            "always_bound": ["client emitted request", "client accepted response"],
            "on_third_emission": ["service accepted request", "service sealed response"],
            "alternatives": ["handler on original body with exact output",
                             "valid client response differs from target service emission or service emitted none",
                             "valid service request differs from target client emission"],
            "fifo_relay_required": False, "application_record_equality_required": False,
            "positive_service_return_required": False, "global_freshness_or_forgery_conclusion": False}


def replay(verus, work):
    lib, hashes = source(work)
    command = flags(verus)
    count = RUN["strict"]([*command, "--no-cheating", lib], work)
    rejected = controls(lib, work, command)
    if BASE["tree"](lib) != hashes:
        raise ValueError("different stage after semantic controls")
    return receipt(count, hashes, rejected)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="active-record-exchange-") as temp:
        result = replay(args.verus.resolve(), Path(temp))
    encoded = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.check and encoded != (HERE / "evidence.json").read_text():
        raise SystemExit("different active record exchange receipt")
    print(encoded, end="")
