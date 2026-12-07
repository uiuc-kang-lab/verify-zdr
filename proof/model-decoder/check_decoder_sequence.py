#!/usr/bin/env python3
"""Check the native call-sequence induction with the production generation model."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT

MODULES = ("decoder_composition", "decoder_sequence")
MUTATIONS = (
    (
        "reuse the first token",
        "tokens[i] as int, raw_after(calls,i)",
        "tokens[0] as int, raw_after(calls,i)",
    ),
    (
        "discard the previous raw cache",
        "raw_after(calls,i), i, c.headers[0]",
        "Seq::empty(), i, c.headers[0]",
    ),
    (
        "report the first logits again",
        "calls[count as int-1].logits == replay",
        "calls[0].logits == replay",
    ),
)


def run(verus, controls):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        crate = directory / "src"
        shutil.copytree(ROOT / "src", crate)
        root = crate / "lib.rs"
        with root.open("a") as f:
            for name in MODULES:
                f.write(f"\n#[cfg(verus_keep_ghost)]\nmod {name};\n")
                shutil.copyfile(HERE / (name + ".rs"), crate / (name + ".rs"))
        command = [
            verus,
            "--crate-type",
            "lib",
            "--cfg",
            'feature="decoder"',
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ]

        def check(options):
            return subprocess.run(
                command + [*options, str(root)],
                cwd=directory,
                capture_output=True,
                text=True,
                check=False,
                env={**os.environ, "RUST_MIN_STACK": "67108864"},
                timeout=3600,
            )

        strict = check(["--no-cheating"])
        if (
            strict.returncode
            or "verified, 0 errors" not in strict.stdout
            or "partial verification" in strict.stdout
        ):
            raise ValueError(strict.stdout + strict.stderr)
        selected = ["--verify-module", "decoder_sequence"]
        scoped = check(selected)
        if (
            scoped.returncode
            or "verification results:: 1 verified, 0 errors" not in scoped.stdout
        ):
            raise ValueError(scoped.stdout + scoped.stderr)
        target = crate / "decoder_sequence.rs"
        source = target.read_text()
        rejected = []
        if controls:
            for label, before, after in MUTATIONS:
                if source.count(before) != 1:
                    raise ValueError(f"unexpected mutation scope for {label}")
                target.write_text(source.replace(before, after))
                bad = check(selected)
                if bad.returncode == 0 or not any(
                    reason in bad.stderr + bad.stdout
                    for reason in (
                        "postcondition not satisfied",
                        "precondition not satisfied",
                        "assertion failed",
                    )
                ):
                    raise ValueError(
                        f"expected a failed proof for {label}: {bad.stdout}{bad.stderr}"
                    )
                rejected.append(label)
        return {
            "strict": next(
                l for l in strict.stdout.splitlines() if "verification results::" in l
            ),
            "sequence_theorem": "prefix_replay",
            "semantic_controls": rejected,
            "hashes": {
                str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in [
                    ROOT / "src/generation_verified.rs",
                    ROOT / "src/decoder_model.rs",
                    ROOT / "src/decoder_cache.rs",
                    *[HERE / (n + ".rs") for n in MODULES],
                ]
            },
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(json.dumps(run(args.verus, args.controls), indent=2))
