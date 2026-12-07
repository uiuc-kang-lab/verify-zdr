#!/usr/bin/env python3
"""Independent finite comparison with the manifest's Hugging Face NFC implementation."""

import hashlib
import json
from pathlib import Path

from check_decoder import ROOT
from encode_reference import Reference
from kv_lifetime_machine import require


def run():
    import tokenizers
    from tokenizers.normalizers import NFC

    manifest = json.loads((ROOT / "models/tokenizer/manifest.json").read_bytes())
    require(
        tokenizers.__version__ == manifest["tokenizers_version"],
        "reference tokenizer version differs",
    )
    lib = next(Path(tokenizers.__file__).parent.glob("tokenizers*.so"))
    hf = NFC()
    ref = Reference()
    counts = {}

    def check(group, inp):
        code, wanted = ref.normalize(inp, 128, 128)
        require(code is None, f"unexpected source capacity error for {inp!r}")
        out = hf.normalize_str(inp).encode()
        wanted = wanted.encode()
        require(
            out == wanted,
            f"normalization mismatch for {[hex(ord(k)) for k in inp]}: HF {out.hex()}, table-model {wanted.hex()}",
        )
        counts[group] = counts.get(group, 0) + 1

    for cp in range(0x110000):
        if not 0xD800 <= cp < 0xE000:
            check("single_scalars", chr(cp))
    for a, b in ref.composed:
        check("composition_pairs", chr(a) + chr(b))
    # One representative for each table class, and both input orders for
    # every combining mark against every class. This exercises class ties,
    # canonical ordering and blocking after a starter.
    anchors = {v: k for k, v in ref.classes.items()}
    for k in ref.classes:
        for a in anchors.values():
            check("mark_class_orders", "a" + chr(k) + chr(a))
            check("mark_class_orders", "a" + chr(a) + chr(k))
    return {
        "tokenizers": tokenizers.__version__,
        "runtime_sha256": hashlib.sha256(lib.read_bytes()).hexdigest(),
        "cases": counts,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
