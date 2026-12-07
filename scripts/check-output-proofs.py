#!/usr/bin/env python3
"""Reject mutations that leak NaN payloads or alter other raw-logit bits."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
original = (root / "src/output.rs").read_text()
verifier = os.environ["ZDR_VERUS"]
mutations = {
    "nan-payload-retained": (
        "values[i] = crate::native_float::from_bits(0x7fc0_0000);",
        "values[i] = crate::native_float::from_bits(bits);",
    ),
    "wrong-canonical-nan-word": (
        "values[i] = crate::native_float::from_bits(0x7fc0_0000);",
        "values[i] = crate::native_float::from_bits(0x7fc0_0001);",
    ),
    "non-nan-bits-changed": (
        "        i += 1;",
        "        if bits == 0x8000_0000u32 { values[i] = 0.0f32; }\n        i += 1;",
    ),
    "uncanonicalized-output-tail": (
        "while i < values.len()", "while i < values.len() && i < 1",
    ),
}


def verify(source):
    with tempfile.TemporaryDirectory(prefix="zdr-output-proofs-") as temp:
        folder = Path(temp)
        (folder / "output.rs").write_text(source)
        (folder / "lib.rs").write_text(
            '#![no_std]\n#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]\n'
            f'#[path = "{root / "src/float_bits.rs"}"] mod float_bits;\n'
            f'#[path = "{root / "src/native_float.rs"}"] pub mod native_float;\n'
            'mod output;\n'
        )
        return subprocess.run(
            [verifier, "--crate-type", "lib", "--no-cheating", str(folder / "lib.rs")],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90,
        )


baseline = verify(original)
if baseline.returncode:
    raise SystemExit(f"Unmodified output boundary failed:\n{baseline.stdout}")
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
