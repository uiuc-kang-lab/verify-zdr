#!/usr/bin/env python3
"""Compare the linked candidate attention against public finite and exceptional histories."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path
import numpy as np

from check_numerical import HERE, DECODER, bind, require
from embedding_vectors import build_linked_runner
from attention_vectors import exp_reference
from first_attention_value_vectors import PATTERNS, expected, pack


def finite_data():
    h = np.arange(16)[:, None]
    i = np.arange(128)[None, :]
    g = np.arange(8)[:, None]
    q = ((h * 13 + i * 17) % 31 - 15).astype("<f4") / np.float32(16)
    keys = np.array(
        [
            ((g * 17 + i * 7 + t * 11) % 29 - 14).astype("<f4") / np.float32(8)
            for t in range(4)
        ]
    )
    vals = np.array(
        [
            ((g * 5 + i * 19 + t * 7) % 37 - 18).astype("<f4") / np.float32(8)
            for t in range(4)
        ]
    )
    # Build four 8-KiB public time classes, each with eight key and value heads.
    return q, keys, vals


def reference(q, keys, vals, pos):
    g = np.arange(16) // 2
    dots = np.zeros((4, 16), dtype="<f4")
    for i in range(128):
        dots = np.add(dots, np.multiply(keys[:, g, i], q[None, :, i]))
    scores = np.divide(dots, np.sqrt(np.float32(128)))
    m = np.max(scores[: min(pos + 1, 4)], axis=0)
    terms = np.array(
        [[exp_reference(x) for x in row] for row in np.subtract(scores, m)], dtype="<f4"
    )
    den = np.zeros(16, dtype="<f4")
    for t in range(pos + 1):
        den = np.add(den, terms[t % 4])
    prob = np.divide(terms, den)
    out = np.zeros((16, 128), dtype="<f4")
    for t in range(pos + 1):
        out = np.add(out, np.multiply(prob[t % 4, :, None], vals[t % 4, g]))
    return out.tobytes()


def run(elf, clang, lld, qemu):
    finite = {}
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        dig, entries, _ = bind(elf, d)
        entries = {k: entries[k] for k in ("attention", "sqrtf")}
        q, k, v = finite_data()
        (d / "queries.bin").write_bytes(q.tobytes())
        (d / "patterns.bin").write_bytes(
            b"".join(k[t].tobytes() + v[t].tobytes() for t in range(4))
        )
        runner = build_linked_runner(
            elf, d, clang, lld, entries, (HERE / "attention_history.S").read_text(), dig
        )
        guard = struct.pack("<Q", 0x91AC)
        for pos, layer in [(0, 0), (1, 27), (7, 14), (8, 0), (2047, 27)]:
            words = reference(q, k, v, pos)
            for cpu in ("max", "cortex-a53"):
                out = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=struct.pack("<QQ", pos, layer),
                    capture_output=True,
                    check=True,
                    timeout=30,
                ).stdout
                require(
                    out == guard + words + guard,
                    f"finite history result or bounds: {pos}/{layer}/{cpu}",
                )
            finite[f"{pos}/{layer}"] = hashlib.sha256(words).hexdigest()
        ed = d / "exceptional"
        ed.mkdir()
        cache = [
            PATTERNS[(7 * h + i) % len(PATTERNS)] for h in range(8) for i in range(128)
        ]
        (ed / "query").write_bytes(b"".join(pack([x] + [0] * 127) for x in PATTERNS))
        (ed / "record").write_bytes(pack([0x3F800000] + [0] * 127) * 8 + pack(cache))
        runner = build_linked_runner(
            elf,
            ed,
            clang,
            lld,
            entries,
            (DECODER / "first_attention_value_fixture.S").read_text(),
            dig,
        )
        special = {}
        for dn in (0, 1):
            want = pack(
                [
                    expected(cache[(h // 2) * 128 + i], x, dn)
                    for h, x in enumerate(PATTERNS)
                    for i in range(128)
                ]
            )
            for cpu in ("max", "cortex-a53"):
                out = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=struct.pack("<I", dn << 25),
                    capture_output=True,
                    check=True,
                    timeout=15,
                ).stdout
                require(
                    out == guard + want + guard,
                    f"exceptional attention result or bounds: {dn}/{cpu}",
                )
            special[f"DN={dn}"] = hashlib.sha256(want).hexdigest()
    return {
        "elf_sha256": dig,
        "finite_positions_and_layers": finite,
        "exceptional_position_zero": special,
        "cpu": ["max", "cortex-a53"],
        "full_calls": 14,
        "raw_output_words": 28672,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
