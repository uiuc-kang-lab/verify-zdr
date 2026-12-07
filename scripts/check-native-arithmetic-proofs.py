#!/usr/bin/env python3
"""Check production arithmetic and reject concrete dependence-proof mutations.

Source scripts/env.sh first. Checks the actual production source with the same
bit-conversion contracts, independently of optional decoder/proof features.
"""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
original = (root / "src/native_float.rs").read_text()
verifier = os.environ["ZDR_VERUS"]
mutations = {
    "missing-native-premise": (
        "pub fn add(a: f32, b: f32) -> (o: f32)\n    requires native_model(), ensures",
        "pub fn add(a: f32, b: f32) -> (o: f32)\n    ensures",
    ),
    "wrong-native-operator": ("{ a + b }", "{ a - b }"),
    "wrong-polynomial-initialization": ("let mut out = 0.0f32;", "let mut out = 1.0f32;"),
    "nan-becomes-infinity": ("return from_bits(0x7fc0_0000);", "return from_bits(0x7f80_0000);"),
    "wrong-range-reduction": ("let rhi = sub(x, hi);", "let rhi = add(x, hi);"),
    "wrong-overflow-scaling": ("let z = mul(y, power(127));", "let z = mul(y, power(126));"),
    "wrong-subnormal-scaling": ("mul(z, power(-126))", "mul(z, power(-125))"),
}


def verify(source):
    with tempfile.TemporaryDirectory(prefix="zdr-production-arithmetic-") as temp:
        folder = Path(temp)
        (folder / "native_float.rs").write_text(source)
        (folder / "lib.rs").write_text(
            '#![no_std]\n#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]\n'
            f'#[path = "{root / "src/float_bits.rs"}"] mod float_bits;\n'
            'pub mod native_float;\n'
        )
        return subprocess.run(
            [verifier, "--crate-type", "lib", "--no-cheating", str(folder / "lib.rs")],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
        )


baseline = verify(original)
if baseline.returncode:
    raise SystemExit(f"Unmodified production arithmetic failed:\n{baseline.stdout}")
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
