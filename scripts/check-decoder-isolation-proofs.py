#!/usr/bin/env python3
"""Reject executable decoder mutations using the complete library proof.

The real step implementation and its paired-execution/reset/replay harnesses
are verified together. These checks exercise the connection between the public
entry point, current-token embedding, all transformer layers, and raw logits.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
verifier = os.environ["ZDR_VERUS"]
environment = os.environ.copy()
environment["RUST_MIN_STACK"] = "67108864"
mutations = {
    "public-step-wrong-token": (
        "let result = self.step_validated(token, logits);",
        "let result = self.step_validated(0, logits);",
    ),
    "last-layer-and-cache-record-omitted": (
        "while layer < LAYERS\n",
        "while layer < LAYERS - 1\n",
    ),
    "previous-hidden-scratch-retained": (
        "self.weights.slice(0, EMB).embedding(token, &mut self.x);",
        "// Mutant retains arbitrary previous hidden scratch instead of embedding.",
    ),
    "public-logit-nan-payload-retained": (
        "crate::output::canonicalize(logits);",
        "// Mutant omits the raw-output NaN boundary.",
    ),
}


with tempfile.TemporaryDirectory(prefix="zdr-decoder-isolation-proofs-") as temp:
    folder = Path(temp)
    # Snapshot once so each mutation is checked against exactly the same source.
    shutil.copytree(root / "src", folder / "src")
    decoder = folder / "src/decoder.rs"
    original = decoder.read_text()

    def verify(source):
        decoder.write_text(source)
        return subprocess.run(
            [verifier, "--crate-type", "lib", "--no-cheating", "--cfg",
             'feature="decoder"', str(folder / "src/lib.rs"),
             "--triggers-mode", "silent"],
            env=environment, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=180,
        )

    baseline = verify(original)
    if baseline.returncode:
        raise SystemExit(f"Unmodified decoder proof failed:\n{baseline.stdout}")
    print(baseline.stdout.strip(), flush=True)
    for name, (before, after) in mutations.items():
        if original.count(before) != 1:
            raise SystemExit(f"{name}: mutation anchor changed")
        result = verify(original.replace(before, after))
        if result.returncode == 0 or not any(message in result.stdout for message in (
            "postcondition not satisfied", "invariant not satisfied", "assertion failed",
            "precondition not satisfied",
        )):
            raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
        print(f"rejected: {name}", flush=True)
