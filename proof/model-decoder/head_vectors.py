#!/usr/bin/env python3
"""Run the real head calls with independently calculated packed-model values."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_heads import source_table
from embedding_breakpoint import command
from embedding_vectors import MODEL_RECORD, build_linked_runner
from matvec_vectors import checkpoint_projection
from norm_call_vectors import OBJ, case, f32, memory, reference, stop_at

CASES = ((0, 0), (17, 1), (151935, 2047))
QUERY, KEY, VALUE = 8296, 16488, 20584
COEFFICIENT = 311164928
BLS = [0xB3E520] * 16 + [
    0xB3E688,
    0xB3E7B4,
    0xB3E8D4,
    0xB3E9F4,
    0xB3EB14,
    0xB3EC34,
    0xB3ED54,
    0xB3EE74,
]


def expected(model, table, token, position):
    _, (q, k, v) = checkpoint_projection(model, token)
    heads = []
    row = struct.unpack_from("<128f", table, 512 * position)
    for data, offset in ((q, 6292480), (k, 6292608)):
        model.seek(COEFFICIENT + 2 * offset)
        weights = model.read(256)
        for n in range(0, len(data), 512):
            raw = data[n : n + 512]
            out = reference(raw, weights)
            x = struct.unpack("<128f", out)
            rot = [0.0] * 128
            for i, (s, c) in enumerate(zip(row[::2], row[1::2])):
                rot[i] = f32(f32(x[i] * c) - f32(x[i + 64] * s))
                rot[i + 64] = f32(f32(x[i + 64] * c) + f32(x[i] * s))
            heads.append((raw, out, struct.pack("<128f", *rot)))
    return heads, v


def observe(conn, model, token, position, *, rows, values):
    start = stop_at(conn, 0xB3DCFC)
    if start[0] != OBJ:
        raise ValueError("invalid constructed decoder")
    # Positive positions enter this isolated prefix with public position/capacity
    # seeded by the fixture. The prefix terminates before any cache read/write.
    if position:
        for off, value in [(40, position), (96, position + 1)]:
            if command(conn, f"M{OBJ + off:x},8:{struct.pack('<Q', value).hex()}") != "OK":
                raise ValueError("position fixture setup failed")
    stop_at(conn, 0xB3E484)
    model_ptr = struct.unpack("<Q", memory(conn, OBJ + 8, 8))[0]
    for h, (raw, normalized, _) in enumerate(rows):
        reg = stop_at(conn, 0xB3A6C0)
        desc = struct.unpack("<3Q", memory(conn, reg[2], 24))
        weight = COEFFICIENT + 2 * (6292480 if h < 16 else 6292608)
        want = (OBJ + QUERY + 512 * h, 128, reg[31] + 248, reg[31] + 272, 128)
        if reg[:5] != want or reg[30] != BLS[h] + 4 or desc != (2, model_ptr + weight, 256):
            raise ValueError(f"head {h} arguments, coefficient or return address")
        if memory(conn, reg[0], 512) != raw:
            raise ValueError(f"head {h} projection input")
        stop_at(conn, BLS[h] + 4)
        if memory(conn, reg[3], 512) != normalized:
            raise ValueError(f"head {h} normalized lanes")
    stop_at(conn, 0xB3EF44)
    if memory(conn, OBJ + QUERY, 12288) != b"".join(row[2] for row in rows):
        raise ValueError(f"token {token} position {position} rotary words")
    if memory(conn, OBJ + VALUE, 4096) != values:
        raise ValueError("V projection clobbered")


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown ELF")
    table = source_table()
    entries = {}
    for filename in (
        "embedding-layout.json",
        "norm-call-layout.json",
        "norm-sqrt-layout.json",
        "matvec-layout.json",
    ):
        entries.update(json.loads((HERE / filename).read_text()))
    entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    profile = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as f:
        if (
            weights.stat().st_size != profile["bytes"]
            or hashlib.file_digest(f, "sha256").hexdigest() != profile["sha256"]
        ):
            raise ValueError("unknown checkpoint")
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            entries,
            (HERE / "embedding_fixture.S").read_text(),
            digest,
        )
        hashes = {}
        for token, pos in CASES:
            heads, values = expected(f, table, token, pos)
            hashes[f"{token}/{pos}"] = hashlib.sha256(b"".join(row[2] for row in heads)).hexdigest()
            for cpu in ("max", "cortex-a53"):
                case(
                    [qemu, "-cpu", cpu, runner],
                    f,
                    token,
                    Path(tmp),
                    pos,
                    partial(observe, rows=heads, values=values),
                )
    return {
        "elf_sha256": digest,
        "model_sha256": profile["sha256"],
        "cases": CASES,
        "cpus": ["max", "cortex-a53"],
        "norm_words": 6 * 3072,
        "rotated_words": 6 * 3072,
        "preserved_v_words": 6 * 1024,
        "rotary_sha256_by_token_position": hashes,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
