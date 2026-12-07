#!/usr/bin/env python3
"""Verify the online packet tester and run its interleaved public channel controls."""

import argparse
import json
import os
import re
import tempfile
from pathlib import Path

import check_executable_observer as base

HERE = base.HERE
C = "causal_receipt_driver"
CONTROLS = {
    "advance_on_unreleased_request": ("Driver::poll", "if !closed && (fields.raw", "if false && !closed && (fields.raw"),
    "guess_missing_receipt": ("Driver::poll", "(fields.raw.is_none() || fields.frame.is_none())", "fields.raw.is_none()"),
    "drop_closed_lane_check": ("Driver::publish", "if self.is_closed(id,rev) {return false;}", "if self.ended {return false;}"),
    "change_first_cut_between_polls": ("Driver::poll", "let (cursor,written)=l.unwrap_or((0u64,op.first_cut));",
        "let (cursor,_)=l.unwrap_or((0u64,op.first_cut)); let written=op.first_cut;"),
    "forget_consumed_bytes": ("Driver::poll", "cursor:cursor+n,written", "cursor:n,written"),
    "swap_bytecode_targets": ("Driver::poll", "self.pc=if v==op.expected {op.yes} else {op.no};",
        "self.pc=if v==op.expected {op.no} else {op.yes};"),
    "wait_after_end": ("Driver::poll", "if !closed && (fields.raw", "if (fields.raw"),
    "same_bit_for_both_continuations": ("undecidable_prefix", "test((p,Seq::empty())) && !test((p,next))",
        "test((p,Seq::empty())) && test((p,next))"),
}


def run(verus, rustc):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        args = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]
        deps = ["-L", f"dependency={work}"]
        crates = (
            ("confined_boundary", base.ROOT / "tee/boundary/src/lib.rs"),
            ("receipt_observer", HERE / "receipt_observer.rs"),
            ("finite_receipt_program", HERE / "finite_receipt_program.rs"),
            (C, HERE / (C + ".rs")),
        )
        counts = {}
        for name, article in crates:
            cmd = [*args, "--crate-name", name, *deps]
            counts[name] = base.strict([*cmd, "--no-cheating", "--compile", "--export", work / (name + ".vir"), article], work)
            deps += ["--import", f"{name}={work}/{name}.vir", "--extern", f"{name}={work}/lib{name}.rlib"]
        vectors = HERE / "causal_receipt_vectors.rs"
        rust = [rustc, "--edition=2021", "-O", vectors, "-L", f"dependency={verus.parent}", "-L", f"dependency={work}"]
        for name in ("receipt_observer", "finite_receipt_program", C):
            rust += ["--extern", f"{name}={work}/lib{name}.rlib"]
        base.capture([*rust, "-o", work / "vectors"], work)
        runtime = json.loads(base.capture([work / "vectors"], work)[1])
        if (runtime["cases"] != 8192 or runtime["indistinguishable_prefix_outcomes"] != [True, False]
                or min(runtime[k] for k in ("waits", "advanced", "early_done", "rejected_late_releases", "revisits")) <= 0):
            raise ValueError("missing interleaving coverage")
        article = work / (C + ".rs")
        code = (HERE / article.name).read_text()
        failures = {}
        for name, (function, old, new) in CONTROLS.items():
            if code.count(old) != 1:
                raise ValueError("changed mutation site: " + name)
            article.write_text(code.replace(old, new))
            status, log = base.capture([*cmd, "--verify-root", "--verify-function", function, article], work, ok=False)
            semantic = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", log, re.M)
            if (not status or not semantic or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                    or not re.search(r"causal_receipt_driver\.rs:\d+:", log)
                    or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
                raise ValueError("missing semantic rejection for " + name + "\n" + log)
            failures[name] = {"function": function, "diagnostic": semantic[1]}
        inputs = [p for _, p in crates[1:]] + [vectors, Path(__file__).resolve(), HERE / "check_executable_observer.py",
                  HERE / "finite-receipt-program-evidence.json"]
        inputs += list((base.ROOT / "tee/boundary/src").glob("*.rs"))
        return {"verified": counts, "compiled_vectors": runtime, "mutations": failures,
                "inputs_sha256": {str(p.relative_to(base.ROOT)): base.sha(p) for p in sorted(inputs)},
                "tools_sha256": {name: base.sha(verus.parent / name) for name in ("verus", "rust_verify", "vstd.vir", "z3")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", base.ROOT / ".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--rustc", default="rustc")
    opts = parser.parse_args()
    print(json.dumps(run(opts.verus.resolve(), opts.rustc), indent=2, sort_keys=True))
