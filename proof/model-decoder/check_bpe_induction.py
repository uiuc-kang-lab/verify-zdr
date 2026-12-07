#!/usr/bin/env python3
"""Verify native merge/search/copy invariants against the production BPE definitions."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT

MUTANTS = (
    ("replace leftmost on equal rank", "if rank<old", "if rank<=old"),
    (
        "read rank as merged token",
        "token:c::word_value(t::MERGES@,i+3)",
        "token:c::word_value(t::MERGES@,i+2)",
    ),
    (
        "copy from the current position",
        "{prior[k+1]} else {prior[k]}",
        "{prior[k]} else {prior[k]}",
    ),
    ("reject an exact output fit", "if out_cap<words.len()", "if out_cap<=words.len()"),
)
PROOFS = [
    "binary_search_step",
    "empty_search",
    "initial_bytes",
    "scan_step",
    "best_bounds",
    "shift_chunk",
    "shifted",
    "reduce_one",
    "stable",
    "publish",
    "inserted",
    "reduced_path",
    "bounded_completion",
    "copy_chunk",
    "short_scratch",
]


def run(verus, controls):
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        src = d / "src"
        src.mkdir()
        for f in (ROOT / "src").glob("tokenizer*.rs"):
            shutil.copyfile(f, src / f.name)
        root = src / "lib.rs"
        modules = ("bpe_induction",)
        shutil.copytree(ROOT / "models/tokenizer", d / "models/tokenizer")
        root.write_text("#![no_std]\nmod tokenizer;\n")
        exports = d / "exports"
        shim = subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", exports],
            check=False,
            capture_output=True,
            text=True,
            env={**os.environ, "ZDR_VERUS": str(verus), "RUST_MIN_STACK": "67108864"},
        )
        if shim.returncode or "verified, 0 errors" not in shim.stdout:
            raise ValueError(shim.stdout + shim.stderr)
        with root.open("a") as f:
            for name in modules:
                f.write(f"\n#[cfg(verus_keep_ghost)]\nmod {name};\n")
                shutil.copyfile(HERE / (name + ".rs"), src / (name + ".rs"))

        def check(args):
            return subprocess.run(
                [
                    verus,
                    "--crate-type",
                    "lib",
                    "--import",
                    f"tokenizer_std_specs={exports / 'std.vir'}",
                    "--extern",
                    f"tokenizer_std_specs={exports / 'libtokenizer_std_specs.rlib'}",
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                    *args,
                    root,
                ],
                check=False,
                capture_output=True,
                text=True,
                cwd=d,
                env={**os.environ, "RUST_MIN_STACK": "67108864"},
                timeout=3600,
            )

        scoped = ["--verify-module", "bpe_induction"]
        p = check(scoped)
        if p.returncode or "15 verified, 0 errors" not in p.stdout:
            raise ValueError(p.stdout + p.stderr)
        p = check(["--no-cheating"])
        if (
            p.returncode
            or "verified, 0 errors" not in p.stdout
            or "partial verification" in p.stdout
        ):
            raise ValueError(p.stdout + p.stderr)
        names = []
        if controls:
            target = src / "bpe_induction.rs"
            source = target.read_text()
            for label, a, b in MUTANTS:
                if source.count(a) < 1:
                    raise ValueError("stale mutation " + label)
                target.write_text(source.replace(a, b, 1))
                bad = check(scoped)
                if not bad.returncode or not any(
                    e in bad.stdout + bad.stderr
                    for e in (
                        "postcondition not satisfied",
                        "precondition not satisfied",
                        "assertion failed",
                    )
                ):
                    raise ValueError(
                        "no semantic failure for " + label + "\n" + bad.stderr
                    )
                names.append(label)
        return {
            "strict": next(
                l for l in p.stdout.splitlines() if "verification results::" in l
            ),
            "scoped_proofs": PROOFS,
            "rejected": names,
            "modules": {
                m: hashlib.sha256((HERE / (m + ".rs")).read_bytes()).hexdigest()
                for m in modules
            },
        }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.verus, a.controls), indent=2))
