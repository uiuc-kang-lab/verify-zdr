#!/usr/bin/env python3
"""Verify the native scan fold and the public BPE piece caller against the production tokenizer."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from check_decoder import HERE, ROOT
from kv_lifetime_machine import require


def run(verus, negative):
    env = os.environ | {"ZDR_VERUS": str(verus), "RUST_MIN_STACK": "67108864"}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "src"
        src.mkdir()
        for p in (ROOT / "src").glob("tokenizer*.rs"):
            shutil.copyfile(p, src / p.name)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        (src / "lib.rs").write_text(
            "#![no_std]\nmod tokenizer;\n#[cfg(verus_keep_ghost)] mod encode_driver_fold;\n#[cfg(verus_keep_ghost)] mod piece_fold;\n"
        )
        (src / "encode_driver_fold.rs").write_bytes(
            (HERE / "encode_driver_fold.rs").read_bytes()
        )
        (src / "piece_fold.rs").write_bytes((HERE / "piece_fold.rs").read_bytes())
        exports = work / "exports"
        subprocess.run(
            ["bash", ROOT / "scripts/verify-stdlib.sh", exports],
            env=env,
            stdout=subprocess.DEVNULL,
            check=True,
        )
        cmd = [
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
        ]

        def check(opts):
            return subprocess.run(
                [*cmd, *opts, src / "lib.rs"],
                cwd=work,
                text=True,
                capture_output=True,
                env=env,
                timeout=1800,
            )

        scope = ["--verify-module", "piece_fold"]
        q = check(scope)
        require(
            q.returncode == 0 and "verified, 0 errors" in q.stdout, q.stdout + q.stderr
        )
        full = check(["--no-cheating"])
        require(
            full.returncode == 0
            and "verified, 0 errors" in full.stdout
            and "partial verification" not in full.stdout,
            full.stdout + full.stderr,
        )
        failed = []
        if negative:
            att = src / "piece_fold.rs"
            original = att.read_text()
            for name, old, new in [
                (
                    "include_last_space_before_text",
                    "white.0>1 {white.2}",
                    "white.0>1 {white.1}",
                ),
                (
                    "miscount_contraction_bytes",
                    "as int==383 {1+encode_scalar",
                    "as int==383 {2+encode_scalar",
                ),
                (
                    "skip_an_extra_scalar",
                    "scan(s,start,kind,i+1,next",
                    "scan(s,start,kind,i+2,next",
                ),
            ]:
                require(original.count(old) == 1, "stale source mutation")
                att.write_text(original.replace(old, new))
                p = check(scope)
                require(
                    p.returncode != 0
                    and any(
                        s in p.stderr + p.stdout
                        for s in (
                            "postcondition not satisfied",
                            "precondition not satisfied",
                            "assertion failed",
                        )
                    ),
                    "mutation did not fail semantically: "
                    + name
                    + "\n"
                    + p.stderr
                    + p.stdout,
                )
                failed.append(name)
        return dict(
            strict=next(
                s for s in full.stdout.splitlines() if "verification results::" in s
            ),
            folds=next(
                s for s in q.stdout.splitlines() if "verification results::" in s
            ),
            rejected_mutations=failed,
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", type=Path, required=True)
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    print(json.dumps(run(args.verus, args.controls), indent=2))
