#!/usr/bin/env python3
"""Verify the raw native decoder cut equations against the production Rust model."""

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path

from check_decoder import HERE, ROOT


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()


def source_fold(verus, controls):
    # The production crate keeps the model modules private. Add the proof module
    # inside a temporary copy of the crate, preserving all original sources.
    path = HERE / "decoder_composition.rs"
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        crate = directory / "src"
        shutil.copytree(ROOT / "src", crate)
        original = (crate / "lib.rs").read_bytes()
        (crate / "lib.rs").write_bytes(
            original + b"\n#[cfg(verus_keep_ghost)]\nmod decoder_composition;\n"
        )
        module = crate / "decoder_composition.rs"
        source = path.read_text()
        common = [
            verus,
            "--crate-name",
            "decoder_join",
            "--crate-type",
            "lib",
            "--cfg",
            'feature="decoder"',
            "--num-threads",
            "1",
            "--triggers-mode",
            "silent",
        ]

        def prove(text, *, full=False):
            module.write_text(text)
            return subprocess.run(
                common
                + (
                    ["--no-cheating"]
                    if full
                    else ["--verify-module", "decoder_composition"]
                )
                + [str(crate / "lib.rs")],
                cwd=directory,
                check=False,
                capture_output=True,
                text=True,
                env={**os.environ, "RUST_MIN_STACK": "67108864"},
                timeout=3600,
            )

        strict = prove(source, full=True)
        result = re.search(
            r"verification results:: (\d+) verified, 0 errors", strict.stdout
        )
        require(
            strict.returncode == 0
            and result
            and "partial verification" not in strict.stdout,
            strict.stdout + strict.stderr,
        )
        ok = prove(source)
        require(
            ok.returncode == 0
            and "verification results:: 3 verified, 0 errors" in ok.stdout,
            ok.stdout + ok.stderr,
        )
        rejected = []
        if controls:
            for label, old, new in [
                (
                    "use V for key cache",
                    "a.cache == h.cache + dc::kv_words(a.key, a.value)",
                    "a.cache == h.cache + dc::kv_words(a.value, a.key)",
                ),
                (
                    "reuse pre-FFN activation",
                    "tr::add_model(residual, weights::matrix_model(v.down, swiglu))",
                    "tr::add_model(nf::canonical_seq(h.hidden), weights::matrix_model(v.down, swiglu))",
                ),
                (
                    "advance position early",
                    "if i == 27 {pos + 1} else {pos}",
                    "if i == 26 {pos + 1} else {pos}",
                ),
                (
                    "drop the last layer",
                    "public_exit(w,h[28],public_logits)",
                    "public_exit(w,h[27],public_logits)",
                ),
            ]:
                require(source.count(old) == 1, f"mutation source changed: {label}")
                bad = prove(source.replace(old, new))
                require(
                    bad.returncode != 0
                    and "postcondition not satisfied" in bad.stderr + bad.stdout,
                    f"{label}: expected a failed theorem, got {bad.stdout}{bad.stderr}",
                )
                rejected.append(label)
    return {
        "production_model_sha256": hash_file(ROOT / "src/decoder_model.rs"),
        "proof_sha256": hash_file(path),
        "partial_module_verified": 3,
        "strict_whole_decoder_crate_verified": int(result.group(1)),
        "semantic_controls": rejected,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(source_fold(a.verus, a.controls), indent=2))
