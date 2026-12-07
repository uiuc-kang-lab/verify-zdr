#!/usr/bin/env python3
"""Verify production weight kernels and reject stale-state/arithmetic mutations.

Source scripts/env.sh first. The baseline includes the actual native arithmetic
implementation and its explicit compiler/hardware premise; no kernel bodies
are replaced with trusted specifications.
"""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
original = (root / "src/weights.rs").read_text()
verifier = os.environ["ZDR_VERUS"]
mutations = {
    "stale-lane-initialization": (
        "let mut sums = [0.0f32; 8];\n            assert forall",
        "let mut sums = [1.0f32; 8];\n            assert forall",
    ),
    "wrong-weight-read": ("Self::Native(w) => w[index],", "Self::Native(w) => w[0],"),
    "wrong-matvec-operand": (
        "let product = mul(weight, inputs[j]);", "let product = mul(weight, weight);",
    ),
    "previous-output-contamination": (
        "y[row] = sum;", "y[row] = add(y[row], sum);",
    ),
}


def verify(source):
    with tempfile.TemporaryDirectory(prefix="zdr-weight-proofs-") as temp:
        folder = Path(temp)
        (folder / "weights.rs").write_text(source)
        (folder / "lib.rs").write_text(
            '#![no_std]\n#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]\n'
            f'#[path = "{root / "src/float_bits.rs"}"] mod float_bits;\n'
            f'#[path = "{root / "src/native_float.rs"}"] pub mod native_float;\n'
            'mod weights;\n'
        )
        return subprocess.run(
            [verifier, "--crate-type", "lib", "--no-cheating", str(folder / "lib.rs")],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90,
        )


baseline = verify(original)
if baseline.returncode:
    raise SystemExit(f"Unmodified production weights failed:\n{baseline.stdout}")
print(baseline.stdout.strip())
for name, (before, after) in mutations.items():
    if original.count(before) != 1:
        raise SystemExit(f"{name}: mutation anchor changed")
    result = verify(original.replace(before, after))
    if result.returncode == 0 or not any(message in result.stdout for message in (
        "postcondition not satisfied", "invariant not satisfied", "assertion failed",
        "precondition not satisfied",
    )):
        raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
    print(f"rejected: {name}")
