#!/usr/bin/env python3
"""Test vector and scalar binary32 edge paths in complete linked SiLU calls."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from functools import cache
from pathlib import Path

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from norm_reference import INF, QNAN, SIGN, finite, magnitude, op
from softmax_scalar import COEFFICIENTS, f32

EDGES = (
    0,
    SIGN,
    1,
    SIGN + 1,
    0x007FFFFF,
    0x00800000,
    0x3F800000,
    0xBF800000,
    0x7F7FFFFF,
    0xFF7FFFFF,
    INF,
    INF | SIGN,
    0x7F800001,
    0xFF801234,
    0x7FC05678,
    0xFFC0ABCD,
    *range(0x42CFF1B3, 0x42CFF1B8),
    *range(0xC2B17216, 0xC2B1721B),
    f32(-88),
    f32(87),
    f32(100),
    f32(-70),
    f32(-0.25),
    f32(0.25),
)


@cache
def source(g, u):
    add = lambda a, b: op("add", a, b, True)
    mul = lambda a, b: op("mul", a, b, True)
    x = g ^ SIGN
    if magnitude(x) > INF:
        e = QNAN
    elif x == INF or (x != INF | SIGN and finite(x) > finite(f32(88.72283935546875))):
        e = INF
    elif x == INF | SIGN or finite(x) < finite(f32(-103.97208404541016)):
        e = 0
    else:
        n = max(
            -150,
            min(
                128,
                int(
                    finite(add(mul(x, f32(1.4426950408889634)), (x & SIGN) | f32(0.5)))
                ),
            ),
        )
        nf = f32(n)
        r = add(
            add(x, mul(nf, f32(0.693145751953125)) ^ SIGN),
            mul(nf, f32(0.000001428606765330187)) ^ SIGN,
        )
        y = 0
        for c in COEFFICIENTS:
            y = add(mul(y, r), f32(c))
        if n > 127:
            e = mul(mul(y, 0x7F000000), f32(2))
        elif n < -126:
            e = mul(mul(y, (n + 126 + 127) << 23), 0x00800000)
        else:
            e = mul(y, (n + 127) << 23)
    return mul(op("div", g, add(f32(1), e), True), u)


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown image")
    counts = {}
    with tempfile.TemporaryDirectory() as tmp:
        layout = json.loads((HERE / "ffn-layout.json").read_text())
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            layout,
            (HERE / "silu_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            for dn in (0, 1):
                for trial in range(8):
                    # Rotate by four so all 32 gates also occur in scalar cleanup.
                    gs = [EDGES[(i + 4 * trial) % 32] for i in range(3072)]
                    us = [EDGES[(3 * i + trial + 7) % 32] for i in range(3072)]
                    words = struct.pack("<6144I", *gs, *us)
                    res = subprocess.run(
                        [qemu, "-cpu", cpu, runner],
                        input=struct.pack("<I", dn << 25) + words,
                        capture_output=True,
                        check=True,
                        timeout=10,
                    ).stdout
                    if len(res) != 24576 or res[12288:] != words[12288:]:
                        raise ValueError("SiLU up buffer changed")
                    vals = struct.unpack_from("<3072I", res)
                    for i, (v, g, u) in enumerate(zip(vals, gs, us, strict=True)):
                        if (QNAN if magnitude(v) > INF else v) != source(g, u):
                            raise ValueError(
                                f"SiLU {cpu} DN={dn} {i=} {g=:08x} {u=:08x} {v=:08x}"
                            )
                counts[f"{cpu}_DN_{dn}"] = 8
    return {
        "elf_sha256": digest,
        "edge_gate_words": [hex(x) for x in EDGES],
        "full_calls": sum(counts.values()),
        "by_cpu_dn": counts,
        "checked_activation_words": sum(counts.values()) * 3072,
        "up_bytes_preserved_per_call": 12288,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
