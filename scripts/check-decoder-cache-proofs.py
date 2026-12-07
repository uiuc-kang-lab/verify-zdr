#!/usr/bin/env python3
"""Verify real decoder cache packing and reject record/cleanup mutations."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
original = (root / "src/decoder_cache.rs").read_text()
verifier = os.environ["ZDR_VERUS"]
mutations = {
    "wrong-key-vector": ("record[i] = k[i].to_bits();", "record[i] = v[i].to_bits();"),
    "wrong-value-word": ("record[1024 + i] = v[i].to_bits();", "record[1024 + i] = 0;"),
    "packing-record-not-cleared": ("record[i] = 0;", "record[i] = 1;"),
}


def verify(source):
    with tempfile.TemporaryDirectory(prefix="zdr-decoder-cache-proofs-") as temp:
        folder = Path(temp)
        (folder / "decoder_cache.rs").write_text(source)
        modules = ["native_float", "float_bits", "session", "cache", "layered_cache"]
        (folder / "lib.rs").write_text(
            '#![no_std]\n#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]\n'
            + "".join(f'#[path = "{root / "src" / (name + ".rs")}"] mod {name};\n' for name in modules)
            + "mod decoder_cache;\n"
        )
        return subprocess.run(
            [verifier, "--crate-type", "lib", "--no-cheating", str(folder / "lib.rs")],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90,
        )


baseline = verify(original)
if baseline.returncode:
    raise SystemExit(f"Unmodified decoder cache packing failed:\n{baseline.stdout}")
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
