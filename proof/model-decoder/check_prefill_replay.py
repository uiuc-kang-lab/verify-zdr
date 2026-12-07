#!/usr/bin/env python3
"""Replay the native prefill/finite selector join inside the unmodified production crate."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT
from check_decoder_sequence import MODULES

MUTANTS = (
    ("allow reordered prompt reads", "read[i] == prompt[i]", "read[i] == prompt[0]"),
    (
        "select on first physical logits",
        "is_first_max(calls.last().logits,best)",
        "is_first_max(calls[0].logits,best)",
    ),
    (
        "publish the following index",
        "sequence(weights,prompt,1) == seq![best as u32]",
        "sequence(weights,prompt,1) == seq![(best + 1) as u32]",
    ),
)


def run(verus, controls):
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        src = d / "src"
        shutil.copytree(ROOT / "src", src)
        root = src / "lib.rs"
        modules = (*MODULES, "generation_prefill")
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
                    "--cfg",
                    'feature="decoder"',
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

        scoped = ["--verify-module", "generation_prefill"]
        p = check(scoped)
        if p.returncode or "2 verified, 0 errors" not in p.stdout:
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
            target = src / "generation_prefill.rs"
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
            "scoped_proofs": ["consumed_prefix", "first_emission"],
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
