#!/usr/bin/env python3
"""Require semantic proof failures for mutations in actual attention kernels."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = ("float_bits", "native_float", "sqrt", "session", "cache", "layered_cache", "decoder_cache",
           "attention_kernels", "decoder_attention")
MUTATIONS = {
    "dot-starts-from-stale-value": ("attention_kernels", "proof { canonical_zero(); }\n    let mut sum = 0.0f32;", "proof { canonical_zero(); }\n    let mut sum = 1.0f32;"),
    "dot-repeats-first-key": ("attention_kernels", "let key = from_bits(keys[i]);", "let key = from_bits(keys[0]);"),
    "accumulation-drops-current-value": ("attention_kernels", "out[i] = add(out[i], product);", "out[i] = product;"),
    "softmax-does-not-update-maximum": ("attention_kernels", "if lt(max, scores[i]) { max = scores[i]; }", "if false { max = scores[i]; }"),
    "softmax-omits-range-shift": ("attention_kernels", "let difference = sub(scores[i], max);", "let difference = scores[i];"),
    "softmax-omits-normalization": ("attention_kernels", "scores[i] = div(scores[i], sum);", "scores[i] = scores[i];"),
    "attention-uses-first-query-head": ("decoder_attention", "let query = &q[head * 128..(head + 1) * 128];", "let query = &q[0..128];"),
    "attention-keeps-old-output": ("decoder_attention", "{ out[d] = 0.0f32; d += 1; }", "{ d += 1; }"),
    "attention-reuses-first-probability": ("decoder_attention", "ak::accumulate(out, values, work[t]);", "ak::accumulate(out, values, work[0]);"),
}


def main() -> None:
    verifier = os.environ["ZDR_VERUS"]
    failure_messages = ("postcondition not satisfied", "invariant not satisfied",
                        "assertion failed", "precondition not satisfied")
    for name, (module, before, after) in MUTATIONS.items():
        original = (ROOT / "src" / f"{module}.rs").read_text()
        if original.count(before) != 1:
            raise SystemExit(f"{name}: mutation anchor changed")
        with tempfile.TemporaryDirectory(prefix="zdr-attention-proof-") as directory:
            temporary = Path(directory)
            mutant = temporary / f"{module}.rs"
            mutant.write_text(original.replace(before, after))
            imports = []
            for dependency in MODULES:
                path = mutant if dependency == module else ROOT / "src" / f"{dependency}.rs"
                imports.append(f'#[path = "{path}"] mod {dependency};')
            source = temporary / "mutation.rs"
            source.write_text("#![no_std]\n" + "\n".join(imports) + "\n")
            result = subprocess.run(
                [verifier, "--crate-type", "lib", "--no-cheating", "--triggers-mode", "silent", str(source)],
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90,
            )
        if result.returncode == 0 or not any(message in result.stdout for message in failure_messages):
            raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
        print(f"rejected: {name}", flush=True)


if __name__ == "__main__":
    main()
