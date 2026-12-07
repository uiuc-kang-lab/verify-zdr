#!/usr/bin/env python3
"""Reject semantic mutations of the actual production transformer kernels.

Includes the actual immutable RoPE data, checked weight readers, square root,
and native arithmetic. No simplified kernel or table stands in for production.
Source scripts/env.sh before running.
"""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
original = (root / "src/transformer.rs").read_text()
mutations = {
    "wrong-normalization-initialization": ("let mut sum = 0.0f32;", "let mut sum = 1.0f32;"),
    "read-previous-normalization-output": (
        "out[i] = nf::mul(scaled, w.get(i));",
        "out[i] = nf::add(out[i], nf::mul(scaled, w.get(i)));",
    ),
    "wrong-rotary-half": (
        "nf::sub(nf::mul(left, c), nf::mul(right, s))",
        "nf::sub(nf::mul(left, c), nf::mul(left, s))",
    ),
    "omit-head-normalization": (
        "norm(&x[start..start + 128], w, &mut normalized);",
        "// missing normalization",
    ),
    "discard-residual-input": ("x[i] = nf::add(x[i], y[i]);", "x[i] = y[i];"),
    "discard-gated-up-input": (
        "gate[i] = nf::mul(activated, up[i]);",
        "gate[i] = nf::mul(activated, 1.0f32);",
    ),
}


def verify(source):
    with tempfile.TemporaryDirectory(prefix="zdr-transformer-proof-") as temp:
        folder = Path(temp)
        (folder / "transformer.rs").write_text(source)
        modules = ["float_bits", "native_float", "weights", "sqrt", "rope", "rope_data"]
        (folder / "lib.rs").write_text(
            '#![no_std]\n#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]\n'
            + "".join(f'#[path = "{root / "src" / (module + ".rs")}"] pub mod {module};\n'
                      for module in modules)
            + 'pub mod transformer;\n'
        )
        environment = os.environ.copy()
        environment.setdefault("RUST_MIN_STACK", "67108864")
        return subprocess.run(
            [environment["ZDR_VERUS"], "--crate-type", "lib", "--no-cheating", str(folder / "lib.rs")],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120, env=environment,
        )


baseline = verify(original)
if baseline.returncode:
    raise SystemExit(f"Unmodified transformer kernels failed:\n{baseline.stdout}")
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
