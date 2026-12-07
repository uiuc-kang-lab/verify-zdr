"""Replay the terminal-view comparison against the original stopped laws."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
ENVELOPE = PROOF / "padded-common-host-envelope"
ENVELOPE_RECEIPT = "1d30e14b4840c9491738094b621bff21e2a834d51661625bc6127a917daed970"
SILENT_STOP = PROOF / "padded-v2-silent-stop-law"
SILENT_STOP_RECEIPT = "3a74577957d263848dd9422b1ccace00b0052f502f93b962d0267a78670a8746"
ORIGINAL = ("adaptive_law", "horizon", "paired_law", "tape_law", "ticket_pairing")
LOCAL = ("views", "application", "absence", "source", "fixture")
CONTROLS = (
    ("silent_stop", "world_keeps_reply_or_absence", "turn_an_absent_original_ticket_into_a_return",
     "Some(reply) => Some(host::Round { action, reply }),\n                None => None,",
     "Some(reply) => Some(host::Round { action, reply }),\n                None => Some(host::Round { action, reply: arbitrary() }),"),
    ("views", "run_reads_terminal_view", "score_an_absent_reply_as_a_conventional_stop",
     "None => (arm.absent)(ticket.0, arm.trace),", "None => (arm.conventional)(arm.trace),"),
    ("application", "one_test", "discard_the_original_weight_of_a_disagreeing_setup",
     "host::weighted(rows, |r: host::Setup<L,R,C>| r.weight, |r: host::Setup<L,R,C>|",
     "host::weighted(rows, |_: host::Setup<L,R,C>| 0nat, |r: host::Setup<L,R,C>|"),
    ("absence", "original_votes", "allow_original_absence_to_ignore_the_scored_journal",
     "None => original(ticket.0,history) == journal_ballot(history),", "None => true,"),
    ("source", "all_original_tests", "skip_right_arm_absence_qualification",
     "&&& absence::compatible(right,r.right,policy,r.tape,initial,test,rm,depth)", "&&& true"),
    ("fixture", "after_one", "erase_the_private_delivery_difference",
     "Some(host::Reply { host: (), environment: delivery }))]",
     "Some(host::Reply { host: (), environment: true }))]"),
)


def read_receipt(directory, expected, pins, identity):
    path = directory / "evidence.json"
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"changed predecessor receipt: {path}")
    pins[str(path.relative_to(ROOT))] = expected
    receipt = json.loads(raw)
    if receipt["toolchain"] != identity:
        raise ValueError(f"changed predecessor verifier identity: {path}")
    count = receipt.get("verified", receipt.get("verified_joined_graph", 0))
    if receipt["strict_flags"] != ["--no-cheating", "--compile"] or count <= 0:
        raise ValueError(f"predecessor receipt lacks strict verification: {path}")
    return receipt["inputs_sha256"]


def staged_bytes(path, pins):
    key = str(path.relative_to(ROOT))
    expected = pins[key]
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"changed proof input: {key}")
    return raw


def local_modules(focus):
    if focus == "fixture":
        return (*LOCAL[:2], focus)
    if focus:
        return LOCAL[:LOCAL.index(focus) + 1]
    return LOCAL


def stage(work, pins, modules_to_verify):
    modules = {}
    for module in ORIGINAL:
        modules[module] = staged_bytes(PROOF / "response-token-budget" / (module + ".rs"), pins)
    modules["envelope"] = staged_bytes(ENVELOPE / "envelope.rs", pins)
    source = staged_bytes(SILENT_STOP / "silent_stop.rs", pins)
    start = b"pub type Table<"
    end = b"#[verifier::reject_recursive_types(S)]"
    if source.count(start) != 1:
        raise ValueError("changed optional-ticket source anchor")
    original = source.index(start)
    fragment = source[original:source.index(end, original)]
    modules["silent_stop"] = (b"use crate::{adaptive_law as law, envelope as host};\n"
                              b"use vstd::prelude::*;\n\nverus! {\n\n" + fragment + b"}\n")
    for module in modules_to_verify:
        modules[module] = staged_bytes(HERE / (module + ".rs"), pins)
    for name, raw in modules.items():
        (work / (name + ".rs")).write_bytes(raw)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {module};\n" for module in modules))
    return lib


def rejected_control(driver, flags, work, lib, control):
    module, function, label, before, after = control
    path = work / (module + ".rs")
    original = path.read_text()
    if original.count(before) != 1:
        raise ValueError(f"changed mutation anchor: {label}")
    path.write_text(original.replace(before, after))
    try:
        args = [*flags, "--verify-only-module", module, "--verify-function", function, lib]
        code, output = driver.run(args, work)
    finally:
        path.write_text(original)
    failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)", output, re.M)
    if (code != 1 or not failure or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
            or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
        raise ValueError(f"{label}: {output[-6000:]}")
    return {"mutation": label, "target": f"{module}::{function}", "error": failure[1]}


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("terminal_view_boundary", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    modules_to_verify = local_modules(focus)
    local = [HERE / (module + ".rs") for module in modules_to_verify]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", RANK, rank["BOUNDARY_CHECK"], *local)}
    pins.update(read_receipt(ENVELOPE, ENVELOPE_RECEIPT, pins, identity))
    original_law = read_receipt(SILENT_STOP, SILENT_STOP_RECEIPT, pins, identity)
    silent = str((SILENT_STOP / "silent_stop.rs").relative_to(ROOT))
    pins[silent] = original_law[silent]

    def authenticate():
        for key, expected in pins.items():
            if sha(ROOT / key) != expected:
                raise ValueError(f"changed proof input: {key}")

    authenticate()
    lib = stage(work, pins, modules_to_verify)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", focus, lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()

    strict = ["--no-cheating", "--compile"]
    verified = verifier.strict([*flags, *strict, lib], work)
    rejected = [rejected_control(verifier, flags, work, lib, control) for control in CONTROLS]
    authenticate()
    return {"verified": verified, "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", choices=LOCAL)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="terminal-view-bound-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
