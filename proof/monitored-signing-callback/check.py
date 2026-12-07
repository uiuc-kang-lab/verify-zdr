#!/usr/bin/env python3
"""Replay the strict source composition, targeted controls, and public archive fixture."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import sys
import subprocess
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGER = runpy.run_path(str(HERE / "stage.py"))
BINDING = runpy.run_path(str(HERE / "binding.py"))
RUNNER = runpy.run_path(str(ROOT / "proof/offer-qualification/check.py"))
sha = RUNNER["sha"]
PARENTS = {
    "proof/online-signing-adapter/evidence.json": "5941efe56e1c7afd50decc76f3b1845164ded4ca8da3aa0d3ab01fa0b3a970af",
    "proof/incremental-signing-monitor/evidence.json": "5d89f29a052d175850a882f4f35997b705c5a8f5aca30aaa205ad0e50f455a84",
    "proof/signing-key-identity/evidence.json": "3b7b724437399c4e5ffeb01e5e910f753f7c5e315a088d9c6cb65587447e01b3",
}
M = "monitored_signing_callback"
R = "monitored_signing_positions"
CONTROLS = [
    ("change wire message at send", M, "send", "self.oracle.send_check_raw(&key,raw,sig);",
     "self.oracle.send_check_raw(&key,sig,sig);"),
    ("audit the opposite answer", M, "receive", "ticket.signature,answer));",
     "ticket.signature,!answer));"),
    ("return a substituted answer", M, "receive", "        answer\n", "        !answer\n"),
    ("drop a pending charge", M, "send", "if self.oracle.pending() is Some {1int}else{0int}",
     "if self.oracle.pending() is Some {0int}else{0int}"),
    ("select verification using the next ordinal", R, "reached", "j==verifications(p).len()",
     "j+1==verifications(p).len()"),
]


def stage(work):
    lib = STAGER["stage"](work)
    BINDING["check"](lib)
    return lib


def parents():
    parents = {}
    for name, expected in PARENTS.items():
        if sha(ROOT / name) != expected:
            raise ValueError("different predecessor " + name)
        receipt = json.loads((ROOT / name).read_bytes())
        for path, digest in (receipt["inputs_sha256"] | receipt["parents_sha256"]).items():
            if sha(ROOT / path) != digest:
                raise ValueError("different predecessor source " + path)
        parents[name] = receipt
    return parents


def controls(args, work, lib):
    rows = {}
    for label, mod, fn, old, new in CONTROLS:
        path = lib.with_name(mod + ".rs")
        original = path.read_text()
        try:
            path.write_text(RUNNER["once"](original, old, new))
            code, report = RUNNER["capture"](
                [*args, "--verify-only-module", mod, "--verify-function", "*" + fn, lib],
                work, ok=False,
            )
        finally:
            path.write_text(original)
        errors = re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$", report, re.M)
        if (not code or not errors or not re.search(re.escape(mod) + r"\.rs:\d+:\d+", report)
            or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?", report, re.M)
            or re.search(r"timeout|timed out|resource limit|rlimit|error\[E", report, re.I)):
            raise ValueError("expected semantic rejection of " + label + "\n" + report)
        rows[label] = {"function": mod + "::" + fn, "errors": sorted(set(errors))}
    return rows


def qualify(verus, work):
    online = json.loads((ROOT / "proof/online-signing-adapter/evidence.json").read_bytes())
    lib = stage(work)
    for name, expected in online["tools_sha256"].items():
        if sha(verus.parent / name) != expected:
            raise ValueError("different verification tool " + name)
    args = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", "--rlimit", "60"]
    count = RUNNER["strict"]([*args, "--no-cheating", lib], work)
    rejected = controls(args, work, lib)
    archive = runpy.run_path(str(HERE / "runtime.py"))["run"](work, lib)
    if archive["archive_calls"] != online["archive"]["archive_calls"]:
        raise ValueError("different public signing-channel transcript")
    paths = [p for p in HERE.iterdir() if p.suffix in {".py", ".md", ".rs"}]
    return {
        "schema": 1,
        "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in paths},
        "staged_modules_sha256": {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob("*.rs"))},
        "tools_sha256": online["tools_sha256"],
        "source_binding_sha256": BINDING["check"](lib),
        "strict_verus_obligations": count,
        "verus_threads": 1,
        "semantic_controls": rejected,
        "archive": archive,
        "source_entries": ["client::approve_monitored", "offer_qualification::verify_decoded_monitored"],
        "normalizer": "signing_key_identity::Keys",
        "occurrence_theorems": ["reached", "increasing", "unique", "client_position"],
        "completion": "real oracle receive, then monitor step with the same request and returned bool",
        "covered_prefix": "operative loss equals receipt_registry_law::monitored(trace).missing",
        "capacity": "terminal None at first overflowing table event; verification and client verdicts continue",
        "host_fixture_is_selected_arm64_execution": False,
        "authenticated_external_signing_history": False,
    }


def provenance(verus):
    receipts = parents()
    online = receipts["proof/online-signing-adapter/evidence.json"]
    monitor = receipts["proof/incremental-signing-monitor/evidence.json"]
    sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    tools = {"rustc": sha(sysroot / "bin/rustc"), "vstd_rlib": sha(verus.parent / "libvstd.rlib")}
    if tools != monitor["erased_tool_sha256"]:
        raise ValueError("different pinned erased Rust compiler or vstd")
    return {"parents_sha256": PARENTS, "erased_tool_sha256": tools,
            "selected_parent_client_sha256": online["selected_parent_client_sha256"]}


def run(verus, work):
    binding = provenance(verus)
    return {**qualify(verus, work), **binding}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="monitored-signing-callback-") as temp:
        report = run(args.verus.resolve(), Path(temp))
    output = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.check:
        if output != (HERE / "evidence.json").read_text():
            raise ValueError("different monitored callback evidence")
        print("matched monitored signing callback evidence")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
