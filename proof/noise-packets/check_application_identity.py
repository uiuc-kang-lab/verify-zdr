#!/usr/bin/env python3
"""Replay public enrollment and application call identity on the existing scheduler."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

from check_application_scheduler import check_hash, stage_scheduler
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = HERE / "application_identity.patch"
VECTORS = HERE / "application_identity_vectors.rs"
PARENT = HERE / "application_scheduler_evidence.json"
PARENT_HASH = "05fc04f0e21139e895d07590df3e39c8ba0d4743ecd238260939ce62ad710efe"
EXPECTED = "7500 bootstrap schedules, 30000 command transitions, four late-interleaved attempts, all five application channels"

# Each altered program verifies under the original 166 judgments. The stronger
# contracts must detect the specified ownership error at its actual method.
CONTROLS = {
    "assign_each_attempt_to_epoch_zero": ("query_driver.rs", "enroll", [
        ("self.attempts.insert(e);", "self.attempts.insert(0);"),
    ]),
    "erase_client_context_in_both_label_and_call": ("query_driver.rs", "step", [
        ("channel:ch,context:self.ctx(ch,id),", "channel:ch,context:if client(ch) {0} else {id},"),
        ("let ctx=if init {self.attempts.slots[id].owner} else {id};", "let ctx=if init {0} else {id};"),
    ]),
    "return_zero_for_every_admission": ("application_scheduler.rs", "setup", [
        ("        action\n    }\n\n    pub fn initiate", "        if matches!(action,Action::Enrolled(_)) { Action::Enrolled(0) } else { action }\n    }\n\n    pub fn initiate"),
    ]),
    "misreport_refused_attempt": ("application_scheduler.rs", "setup", [
        ("if ctx >= self.services.seats.len() || self.clients.seats.len() == self.clients.limit {\n                return Action::Refused;",
         "if ctx >= self.services.seats.len() || self.clients.seats.len() == self.clients.limit {\n                return Action::Recorded;"),
    ]),
}


def stage_identity(work):
    root = stage_scheduler(work)
    check_hash(PARENT, PARENT_HASH)
    expected = json.loads(PARENT.read_bytes())["staged_sha256"]
    actual = {p.name: sha(p) for p in root.parent.glob("*.rs")}
    if actual != expected:
        raise ValueError("base Rust articles differ from the verified scheduler")
    capture(["patch", "--batch", "--forward", "--fuzz=0", "-p1", "-i", PROOF], root.parent)
    return root


def checked_mir(work, root, rustc, verus):
    # Rust's MIR includes the source spans of impls and closures in their
    # printed identifiers. Strip only those coordinates; retain all functions,
    # instructions, constants, callees, control flow and unwind paths.
    path = work / "scheduler.mir"
    capture([rustc, "--edition=2021", "--crate-name", "application_scheduler", "--crate-type", "rlib", "--emit=mir",
             "--remap-path-prefix", f"{root.parent.parent.parent}=/SOURCE", "-Awarnings",
             "-L", f"dependency={verus.parent}", "--extern", f"vstd={verus.parent}/libvstd.rlib",
             "-o", path, root], work)
    mir = re.sub(rb'((?:<impl at |\{closure@)/SOURCE/[^<>\n{}]+?\.rs):\d+:\d+: \d+:\d+', rb'\1', path.read_bytes())
    return mir


def rejection(work, root, flags, name, method):
    status, log = capture([*flags, root], work, ok=False)
    source = (root.parent / name).read_text()
    start = re.search(r"^    (?:pub )?fn " + method + r"\b", source, re.M)
    end = re.search(r"^    }", source[start.end():], re.M)
    limits = (source.count("\n", 0, start.start()) + 1, source.count("\n", 0, start.end() + end.end()) + 1)
    diagnostics = re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)"
                             r"\n\s*--> [^\n]*?([^/]+\.rs):(\d+):\d+", log, re.M)
    if (not status or not diagnostics or any(file != name or not limits[0] <= int(line) <= limits[1]
                                             for _, file, line in diagnostics)
            or not re.search(r"^verification results:: 168 verified, 1 errors?$", log, re.M)
            or re.search(r"timeout|timed out|rlimit|resource limit|partial verification|error\[E", log, re.I)):
        raise ValueError(f"ownership mutation failed outside {name}::{method}\n{log}")
    return sorted({kind for kind, _, _ in diagnostics})


def checks(work, base, enhanced, flags):
    result = {}
    for label, (name, method, changes) in CONTROLS.items():
        for root in (base, enhanced):
            file = root.parent / name
            original = file.read_text()
            changed = original
            for old, new in changes:
                if changed.count(old) != 1:
                    raise ValueError(f"ambiguous control site {label}")
                changed = changed.replace(old, new)
            file.write_text(changed)
            try:
                if root == base:
                    if strict([*flags, root], work) != 166:
                        raise ValueError("unexpected original coverage")
                else:
                    result[label] = {"original_verified": 166, "new_rejection": rejection(work, root, flags, name, method),
                                     "method": name + "::" + method}
            finally:
                file.write_text(original)
    return result


def run(work, verus, rustc):
    base = stage_scheduler(work / "base")
    strengthened = stage_identity(work / "strengthened")
    flags = [verus, "--crate-name", "application_scheduler", "--crate-type", "lib", "--no-cheating",
             "--triggers-mode", "silent", "--num-threads", "3", "--out-dir", work]
    parent = json.loads(PARENT.read_bytes())
    for name, digest in parent["tools_sha256"].items():
        check_hash(verus.parent / name, digest)
    _, compiler = capture([rustc, "-Vv"], work)
    if compiler.strip() != parent["rustc"]:
        raise ValueError("unexpected rustc for the MIR comparison")
    verified = strict([*flags, strengthened], work)
    if verified != 169:
        raise ValueError(f"expected 169 full judgments, got {verified}")
    mir = checked_mir(work, base, rustc, verus)
    if checked_mir(work, strengthened, rustc, verus) != mir:
        raise ValueError("strengthening changed the executable MIR")
    rust = [rustc, "--edition=2021", "-L", f"dependency={verus.parent}"]
    capture([*rust, "--crate-name", "application_scheduler", "--crate-type", "rlib", "--out-dir", work,
             "--extern", f"vstd={verus.parent}/libvstd.rlib", strengthened], work)
    capture([*rust, "--extern", f"application_scheduler={work}/libapplication_scheduler.rlib", "-o", work / "run", VECTORS], work)
    _, output = capture([work / "run"], work)
    if output.strip() != EXPECTED:
        raise ValueError("unexpected bootstrap or routing vector coverage")
    controls = checks(work, base, strengthened, flags)
    sources = [PARENT, PROOF, VECTORS, Path(__file__), HERE / "application_scheduler_vectors.rs",
               HERE / "check_application_scheduler.py", HERE / "check_executable_observer.py"]
    return {"verified_including_dependencies": verified, "runtime": output.strip(),
            "identical_normalized_rust_mir_sha256": hashlib.sha256(mir).hexdigest(), "printed_mir_bytes": len(mir),
            "semantic_controls": controls, "staged_sha256": {p.name: sha(p) for p in sorted(strengthened.parent.glob("*.rs"))},
            "input_sha256": {str(p.resolve().relative_to(ROOT)): sha(p) for p in sources},
            "tools_sha256": parent["tools_sha256"], "rustc": compiler.strip()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp), args.verus.resolve(), args.rustc), indent=2, sort_keys=True))
