#!/usr/bin/env python3
"""Verify the byte, token and bounded text folds against production tokenizer definitions."""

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
    ("drop prior emitted bytes", "out + step.1", "step.1"),
    (
        "decode first ID for every iteration",
        "states[i],tokens[i],cap",
        "states[i],tokens[0],cap",
    ),
    ("misencode the replacement character", "0xbfu8", "0xbeu8"),
)


def run(verus, controls):
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        src = d / "src"
        src.mkdir()
        for f in (ROOT / "src").glob("tokenizer*.rs"):
            shutil.copyfile(f, src / f.name)
        root = src / "lib.rs"
        modules = ("text_decode_folds",)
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

        scoped = ["--verify-module", "text_decode_folds"]
        p = check(scoped)
        if p.returncode or "6 verified, 0 errors" not in p.stdout:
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
            target = src / "text_decode_folds.rs"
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
            "scoped_proofs": [
                "byte_trace",
                "lookup",
                "ordinary_token",
                "push_bound",
                "token_trace",
                "accepted_text",
            ],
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
