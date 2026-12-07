#!/usr/bin/env python3
"""Require real proof failures for representative unsound changes."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent
original = (root / "lib.rs").read_text()
mutations = {
    "missing-native-premise": (
        "pub fn add(a: f32, b: f32) -> (o: f32)\n    requires native_model(),",
        "pub fn add(a: f32, b: f32) -> (o: f32)",
    ),
    "wrong-dot-initialization": ("let mut sum = 0.0f32;", "let mut sum = 1.0f32;"),
    "old-cache-history": ("    cache.begin();", "    // omitted begin"),
    "missing-cleanup": ("    cache.finish();", "    // omitted finish"),
    "expose-nan-payload": (
        "if (bits & 0x7fff_ffffu32) > 0x7f80_0000u32 { None } else { Some(bits) }",
        "Some(bits)",
    ),
    "wrong-polynomial-initialization": ("let mut out = 0.0f32;", "let mut out = 1.0f32;"),
}

for name, (before, after) in mutations.items():
    assert original.count(before) == 1, (name, "mutation anchor changed")
    # Keep modules resolved relative to the original file without touching it.
    source = original.replace(before, after)
    source = source.replace('"../../src/session.rs"', f'"{root.parent.parent / "src/session.rs"}"')
    source = source.replace("mod bit_contracts;", f'#[path = "{root / "bit_contracts.rs"}"]\nmod bit_contracts;')
    with tempfile.TemporaryDirectory(prefix="zdr-native-proof-") as temp:
        path = Path(temp) / "mutation.rs"
        path.write_text(source)
        result = subprocess.run(
            [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--no-cheating", str(path)],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
        )
    if result.returncode == 0 or not any(message in result.stdout for message in (
        "postcondition not satisfied", "invariant not satisfied", "assertion failed",
        "precondition not satisfied",
    )):
        raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
    print(f"rejected: {name}")
