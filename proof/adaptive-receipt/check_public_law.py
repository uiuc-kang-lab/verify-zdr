#!/usr/bin/env python3
"""Verify the public receipt projection and independently weighted application tests."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("receipt_checks", HERE.parent / "attested-receipt/check.py")
checks = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checks)
checks.OUT = Path(os.environ.get("ZDR_PROOF_OUTPUT", checks.ROOT / "target/receipt-public-law"))

# Each control selects its own affected proof and must reach a failed VC.
CONTROLS = [
    ("announcement-at-empty-history", "same_snapshot", "receipt_public_law",
     "let x = source(h,l).input();", "let x = source(Seq::empty(),l).input();"),
    ("response-from-current-attempt", "same_snapshot", "receipt_public_law",
     "app::actual(source,h,l).input().received,", "source(h,l).input().received,"),
    ("charge-matching-packet", "first_event", "binding_experiment",
     "if app::missing(a,pubdata,h,p) {Some(Hit", "if !app::missing(a,pubdata,h,p) {Some(Hit"),
    ("erase-atom-weight", "pushforward", "receipt_public_law",
     ".push(((a,project(source)),w))", ".push(((a,project(source)),0nat))"),
    ("count-duplicate-atom", "overlapping_tables", "receipt_public_law",
     "if support(prev).contains(x) {0nat} else {excess(xs,ys,x)}", "excess(xs,ys,x)"),
    ("omit-other-total", "overlapping_tables", "receipt_public_law",
     "let left = atom(xs,x)*dist::weight(ys);", "let left = atom(xs,x);"),
]


def inputs():
    files = checks.fingerprints()
    files[str(Path(__file__).resolve().relative_to(checks.ROOT))] = checks.digest(Path(__file__))
    return files


def control(name, function, module, before, after):
    with tempfile.TemporaryDirectory(prefix="receipt-public-law-") as tmp:
        src = Path(tmp) / "src"
        shutil.copytree(checks.SRC, src)
        target = src / (module + ".rs")
        text = target.read_text()
        if text.count(before) != 1:
            raise ValueError(f"{name}: expected one mutation site")
        target.write_text(text.replace(before, after))
        log = checks.OUT / (name + ".log")
        code, output = checks.run([
            "bash", "-c", 'source scripts/env.sh && exec "$ZDR_VERUS" "$@"', "verus",
            "--crate-type", "lib", "--triggers-mode", "silent", "--verify-only-module",
            "receipt_public_law", "--verify-function", function, str(src / "lib.rs"),
        ], log)
        if (not code or not re.search(r"^verification results:: 0 verified, 1 errors?\b", output, re.M)
                or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output)
                or "receipt_public_law.rs:" not in output
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", output, re.I)):
            raise ValueError(f"{name}: expected a semantic failure in {function}; inspect {log}")
        print(f"Rejected {name}", flush=True)
        return {"function": function, "log_sha256": checks.digest(log)}


def main():
    checks.OUT.mkdir(parents=True, exist_ok=True)
    receipt = checks.OUT / "receipt.json"
    receipt.unlink(missing_ok=True)
    before = inputs()
    version = subprocess.check_output(
        ["bash", "-c", 'source scripts/env.sh && "$ZDR_VERUS" --version'], cwd=checks.ROOT, text=True
    )
    good = checks.verus(checks.SRC, "boundary")
    rejected = {case[0]: control(*case) for case in CONTROLS}
    if before != inputs():
        raise ValueError("inputs changed during replay")
    receipt.write_text(json.dumps({
        "schema": 1, "inputs": before, "verus": version,
        "strict_boundary": good, "semantic_controls": rejected,
    }, sort_keys=True, indent=2) + "\n")
    print(f'{good["verified"]} verified, {len(rejected)} controls rejected. {receipt}')


if __name__ == "__main__":
    os.environ.setdefault("RUST_MIN_STACK", "67108864")
    main()
