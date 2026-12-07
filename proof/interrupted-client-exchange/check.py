#!/usr/bin/env python3
"""Check the monitored client's authorization with a possibly interrupted service."""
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
CLIENT, SERVICE = STAGE["CLIENT"], STAGE["SERVICE"]
CLIENT_CHECK = runpy.run_path(str(CLIENT / "check.py"))
RUNNER = CLIENT_CHECK["RUNNER"]
SUPPORT = CLIENT_CHECK["OWNED_STAGE"]
CONTROLS = [
    ("discard the client receive prefix", "interrupted_client_exchange", "authorized",
     "&& prefix(c.received.skip(c.rx.len() as int),s.sent.skip(s.tx.len() as int))", "&& true"),
    ("discard the service receive prefix", "interrupted_client_exchange", "authorized",
     "prefix(s.received.skip(s.rx.len() as int),c.sent.skip(c.tx.len() as int))", "true"),
    ("demand full receipt delivery on client success", "interrupted_client_frames", "exchange",
     "prefix(receipt_wire,frame(client_out[3])),", "receipt_wire==frame(client_out[3]),"),
    ("detach the service channel from the exact paired call", "interrupted_client_exchange", "on_pair",
     "a.exchange.transport==pair.server()", "true"),
    ("give the application the entire service scratch output", "interrupted_client_exchange", "authorized",
     "c.output()==e.produced.take(c.output().len() as int)", "c.output()==e.produced"),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(lib):
    return {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob("*.rs"))}


def stage(work):
    return STAGE["stage"](work)


def controls(lib, work, flags):
    captured = {}
    for name, module, function, original, variant in CONTROLS:
        path = lib.with_name(module + ".rs")
        source = path.read_text()
        path.write_text(RUNNER["once"](source, original, variant))
        try:
            status, log = RUNNER["capture"]([*flags, "--verify-only-module", module,
                                           "--verify-function", "*" + function, lib], work, ok=False)
        finally:
            path.write_text(source)
        errors = sorted(set(re.findall(
            r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", log, re.M)))
        rejected = re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
        incidental = re.search(r"rlimit|resource limit|timed out|timeout|error\[E", log, re.I)
        if not status or not errors or not rejected or incidental or module + ".rs:" not in log:
            raise ValueError("unexpected control result: " + name + "\n" + log)
        captured[name] = {"checked_function": module + "::" + function, "errors": errors}
    return captured


def qualify(verus, work):
    lib = stage(work)
    pins = json.loads((CLIENT / "evidence.json").read_bytes())["tools_sha256"]
    for name, pin in pins.items():
        if sha(verus.parent / name) != pin:
            raise ValueError("different verifier " + name)
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "60",
             "--triggers-mode", "silent"]
    rejected = controls(lib, work, flags)
    count = RUNNER["strict"]([*flags, "--no-cheating", lib], work)
    return {"strict_verus_obligations": count, "verus_threads": 1, "tools_sha256": pins,
            "semantic_controls": rejected, "staged_modules_sha256": tree(lib)}


def read_parents():
    pins = json.loads((HERE / "parents.json").read_bytes())
    expected = {str((p / "evidence.json").relative_to(ROOT)) for p in (CLIENT, SERVICE)}
    if set(pins) != expected:
        raise ValueError("incomplete predecessor list")
    records = {}
    for name, pin in pins.items():
        path = ROOT / name
        if sha(path) != pin:
            raise ValueError("different parent " + name)
        record = json.loads(path.read_bytes())
        for input_name, binding in (record["inputs_sha256"] | record["parents_sha256"]).items():
            if sha(ROOT / input_name) != binding:
                raise ValueError("different parent source " + input_name)
        records[path.parent.name] = record
    return pins, records


def declaration(source, signature):
    body = SUPPORT["function"](source, signature)
    # The independently checked service can choose a resource limit and a
    # separate solver instance for its long, single ordinary entry point.
    prefix = source[:source.index(signature)]
    attributes = re.search(r"(?:#\[verifier::(?:spinoff_prover|rlimit\(\d+\))\]\n)*\Z", prefix)
    return attributes.group() + body


def check_stages(work, qualified, records):
    client = CLIENT_CHECK["stage"](work / "client")
    service = runpy.run_path(str(SERVICE / "stage.py"))["stage"](work / "service")
    joined = stage(work / "joined")
    original, independent, result = tree(client), tree(service), tree(joined)
    for p, items in ((CLIENT, original), (SERVICE, independent)):
        if items != records[p.name]["staged_modules_sha256"]:
            raise ValueError("different independent parent stage " + p.name)
    if result != qualified["staged_modules_sha256"]:
        raise ValueError("different checked integration")
    additions = {"interrupted_service_evidence.rs", "interrupted_service_response.rs",
                 "interrupted_client_frames.rs", "interrupted_client_exchange.rs"}
    if set(original) | additions != set(result):
        raise ValueError("unexpected integrated module inventory")
    changed = {name for name in original if original[name] != result[name]}
    if changed != {"noise_nk.rs", "lib.rs", "effects.rs"}:
        raise ValueError("unexpected change to monitored client " + str(changed))
    for name in ("interrupted_service_evidence.rs", "interrupted_service_response.rs"):
        if result[name] != independent[name]:
            raise ValueError("different returning service witness " + name)
    if joined.with_name("noise_nk.rs").read_text() != (
            client.with_name("noise_nk.rs").read_text() + "\n" + (HERE / "flight.rs").read_text()):
        raise ValueError("unexpected change to numerical Noise channel")
    service_source = service.with_name("effects.rs").read_text()
    joined_source = joined.with_name("effects.rs").read_text()
    signatures = ("pub fn serve<", "fn write_frame<", "fn emit<")
    bodies = {}
    restored = joined_source
    client_source = client.with_name("effects.rs").read_text()
    for sig in signatures:
        upstream = declaration(service_source, sig)
        body = declaration(joined_source, sig)
        if upstream != body:
            raise ValueError("interrupted service source differs: " + sig)
        bodies[sig] = hashlib.sha256(body.encode()).hexdigest()
        restored = RUNNER["once"](restored, body, declaration(client_source, sig))
    restored = RUNNER["once"](restored, "\n#[cfg(verus_keep_ghost)]\nuse crate::interrupted_service_evidence as cut;", "")
    if restored != client_source:
        raise ValueError("unexpected effect outside the interrupted server helpers")
    registration = joined.read_text().removeprefix(client.read_text())
    modules = re.findall(r"pub mod ([a-z_]+);", registration)
    if sorted(m + ".rs" for m in modules) != sorted(additions):
        raise ValueError("different joined module registration")
    return bodies


def freeze(qualified, work):
    pins, records = read_parents()
    service_functions = check_stages(work, qualified, records)
    files = [p for p in HERE.iterdir() if p.suffix in {".rs", ".md", ".py"} or p.name == "parents.json"]
    files += [CLIENT / "check.py", SERVICE / "stage.py", HERE.parent / "owned-duplex-session/stage.py",
              HERE.parent / "offer-qualification/check.py", HERE.parent / "noise-packets/check_executable_observer.py"]
    return {"schema": 1, **qualified, "parents_sha256": pins,
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in files},
            "service_function_sha256": service_functions,
            "frame_examples": runpy.run_path(str(HERE / "examples.py"))["exercise"](),
            "client_producer": "owned_duplex_session::authorize",
            "service_producer": "interrupted_service_response::serve",
            "attempted": "interrupted_service_response::attempted",
            "result": "interrupted_client_exchange::result",
            "theorem": "interrupted_client_exchange::authorized",
            "exact_pair_theorem": "interrupted_client_exchange::on_pair",
            "cancellation": "interrupted_client_frames::frame_prefix",
            "relay": ["service read prefix of client write", "client read prefix of service write"],
            "requires_service_success": False, "requires_service_receipt_delivery": False,
            "requires_receipt_digest_agreement": False, "response_frame_fully_written": True,
            "phase_binding": {"WriteStopped": "full response written, no receipt bytes",
                              "ReadStopped": "I/O and fewer than 36 receipt bytes",
                              "InvalidReceipt": "whole client digest differs from service digest",
                              "Confirmed": "whole receipt frame, equal response digests"},
            "local_key_slots": 4, "local_provider_interpretations": 4,
            "issuer_decision_snapshot_retained": True, "at_decision_ownership_exceptions": 5}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="interrupted-client-exchange-") as tmp:
        base = Path(tmp)
        checked = qualify(args.verus.resolve(), base / "proof")
        receipt = freeze(checked, base / "bindings")
    encoded = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if args.check and encoded != (HERE / "evidence.json").read_text():
        raise SystemExit("different interrupted-client-exchange receipt")
    print(encoded, end="")
