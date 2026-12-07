"""Replay a terminal trace on the original optional law and native packet machine."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
SILENT = PROOF / "padded-v2-silent-stop-law"
HOST = PROOF / "padded-common-host-envelope"
ROSTER = PROOF / "padded-interleaved-roster"
DELAYED = PROOF / "padded-delayed-request/delayed.rs"
CHUNKS = PROOF / "padded-packet-roster-bridge/packet_chunks.rs"
TYPED = PROOF / "padded-generic-scored-application/typed_application.rs"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "terminal_trace.rs"
CONTROLS = (
    ("accept_an_unselected_host_action", "depth > 0 && action == Some(step.action)", "depth > 0"),
    ("accept_a_different_original_ticket", "&&& tickets[step.ticket as int] == value", "&&& true"),
    ("accept_unlicensed_silence", "&&& (source.guide.licensed_stop)(model, history, step.action, step.successor)\n"
     "                &&& silent::at_stop(game, after, tape, history)\n                &&& (source.missing)",
     "&&& silent::at_stop(game, after, tape, history)\n                &&& (source.missing)"),
)


def excerpt(path, start, end):
    value = path.read_text()
    first = value.index(start)
    return value[first:value.index(end, first + len(start))]


def stage(work, pins, sha):
    modules = [PROOF / "response-token-budget" / (name + ".rs")
               for name in ("adaptive_law", "horizon", "tape_law", "paired_law", "ticket_pairing")]
    modules.extend((HOST / "envelope.rs", ROSTER / "machine.rs", SOURCE))
    parts = (
        ("delayed", DELAYED, "pub struct Parked", "pub open spec fn park<", "use roster::stopped as st;"),
        ("tester", ROSTER / "tester.rs", "pub struct Worker", "pub open spec fn channel<",
         "use roster::{stopped as st, two};"),
        ("hybrid", ROSTER / "hybrid.rs", "pub type Roster=", "pub open spec fn carrier(",
         "use crate::tester as t;"),
        ("packet_chunks", CHUNKS, "pub struct Cursor", "#[verifier::reject_recursive_types(S)]",
         "use crate::machine as m;"),
        ("typed_application", TYPED, "#[verifier::reject_recursive_types(S)]",
         "#[verifier::reject_recursive_types(X)]", "use crate::{envelope as host, hybrid, machine as m};"),
        ("silent_stop", SILENT / "silent_stop.rs", "pub type Table<", "pub proof fn exterior_comparison<",
         "use crate::{adaptive_law as law, envelope as host, machine as m, packet_chunks as chunks, "
         "tape_law, typed_application as typed};"),
    )
    for source in (*modules, *(path for _, path, _, _, _ in parts)):
        if pins.get(str(source.relative_to(ROOT))) != sha(source):
            raise ValueError(f"unpinned staged original input: {source}")
    for source in modules:
        shutil.copyfile(source, work / source.name)
    for name, path, start, end, imports in parts:
        body = excerpt(path, start, end)
        (work / (name + ".rs")).write_text(imports + "\nuse vstd::prelude::*;\nverus! {\n" + body + "}\n")
    lib = work / "lib.rs"
    names = [source.stem for source in modules] + [name for name, _, _, _, _ in parts]
    lib.write_text("".join(f"pub mod {name};\n" for name in names))
    return lib


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("deterministic_terminal_trace", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    for parent in (SILENT, HOST):
        receipt = parent / "evidence.json"
        verified = json.loads(receipt.read_bytes())
        if verified["toolchain"] != identity:
            raise ValueError(f"wrong toolchain for {parent.name}")
        for name, digest in verified["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting original proof input: {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        if parent == SILENT:
            exports = verified["exports_sha256"]
    for path in (HERE / "check.py", SOURCE, RANK, REJECT):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed original input: {name}")
        for name, digest in exports.items():
            where = boundary if "confined_boundary" in name else roster
            if sha(where / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    authenticate()
    lib = stage(work, pins, sha)
    flags = rank["flags"](verus, boundary, roster)
    partial = [*flags, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output[-14000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        reject(driver, [*partial, "--verify-function", "first_outcome", lib],
               work, lib.with_name(SOURCE.name), name, "first_outcome", before, after)
        for name, before, after in CONTROLS
    ]
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *mode, lib], work)
    authenticate()
    return {"verified": count, "rejected": controls, "strict_flags": mode, "article_threads": 1,
            "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-deterministic-terminal-trace-") as directory:
        result = check(Path(directory), options.boundary.resolve(), options.roster.resolve(), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
