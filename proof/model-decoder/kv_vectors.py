#!/usr/bin/env python3
"""Check cache bytes, metadata and the real attention ABI on original ARM code."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

from check_decoder import HERE, IMAGES, integration
from check_heads import source_table
from embedding_breakpoint import command
from embedding_vectors import MODEL_RECORD, build_linked_runner
from head_vectors import CASES, expected
from kv_cuts import ATTENTION, BEGIN, GUARD, REJECT
from norm_call_vectors import OBJ, case, memory, stop_at

REJECTIONS = {
    "full": (40, 1, 8),
    "next_layer": (48, 1, 8),
    "width": (56, 2047, 8),
    "inactive": (88, 0, 1),
    "remaining": (72, 2047, 8),
}


def write(conn, ptr, data):
    for i in range(0, len(data), 256):
        chunk = data[i : i + 256]
        if command(conn, f"M{ptr + i:x},{len(chunk):x}:{chunk.hex()}") != "OK":
            raise ValueError("failed to seed fixture memory")


def observe(conn, model, token, position, *, packed, query, fault=None):
    start = stop_at(conn, 0xB3DCFC)
    if start[0] != OBJ:
        raise ValueError("wrong decoder")
    if position:
        for off, n in (
            (32, position + 1),
            (40, position),
            (64, 0x50000000),
            (72, (position + 1) * 57344),
            (80, position * 57344),
            (96, position + 1),
        ):
            write(conn, OBJ + off, struct.pack("<Q", n))
    at = stop_at(conn, BEGIN)
    sp = at[31]
    cache, capacity_words, used = struct.unpack("<3Q", memory(conn, OBJ + 64, 24))
    if (capacity_words, used) != ((position + 1) * 57344, position * 57344):
        raise ValueError("incorrect initial cache geometry")
    target = cache + 4 * used
    if memory(conn, OBJ + 16488, 8192) != packed or memory(conn, OBJ + 8296, 8192) != query:
        raise ValueError("original K, V or Q before append differs from independent checkpoint")
    guard = bytes.fromhex("d400c31a8fe06b32")
    if position:
        write(conn, target - 8, guard)
    write(conn, target + 8192, guard)
    write(conn, target, b"\xa5" * 64)
    stop_at(conn, 0xB3EF54)
    if memory(conn, sp + 272, 4096) != packed[:4096]:
        raise ValueError("first real copy")
    stop_at(conn, GUARD)
    if memory(conn, sp + 272, 8192) != packed:
        raise ValueError("second real copy")
    if fault:
        off, v, size = REJECTIONS[fault]
        write(conn, OBJ + off, v.to_bytes(size, "little"))
        before = memory(conn, target, 8192)
        metadata = memory(conn, OBJ + 24, 80)
        stop_at(conn, REJECT)
        if memory(conn, target, 8192) != before or memory(conn, OBJ + 24, 80) != metadata:
            raise ValueError(f"rejected {fault} modified cache before reset")
        return
    call = stop_at(conn, ATTENTION)
    shape = (OBJ + 24, 0, position, OBJ + 8296, 2048, OBJ + 61544, 2048, OBJ + 24680)
    if (
        call[:8] != shape
        or memory(conn, call[31], 8) != struct.pack("<Q", 2048)
        or call[31] != sp
        or call[30] != 0xB3F044
    ):
        raise ValueError("wrong attention ABI")
    if memory(conn, target, 8192) != packed or memory(conn, OBJ + 8296, 8192) != query:
        raise ValueError("cache append or preserved query")
    if memory(conn, sp + 272, 8192) != packed:
        raise ValueError("physical staging record at attention entry")
    # [layers,capacity,position,next_layer,width,cache,limit,used] in native layout.
    meta = struct.unpack("<8Q", memory(conn, OBJ + 24, 64))
    if (
        meta != (28, position + 1, position, 1, 2048, cache, capacity_words, used + 2048)
        or memory(conn, OBJ + 88, 1) != b"\x01"
    ):
        raise ValueError("published cache metadata")
    if (position and memory(conn, target - 8, 8) != guard) or memory(
        conn, target + 8192, 8
    ) != guard:
        raise ValueError("changed a neighboring cache word")


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    entries = {}
    for file in (
        "embedding-layout.json",
        "norm-call-layout.json",
        "norm-sqrt-layout.json",
        "matvec-layout.json",
        "attention-layout.json",
    ):
        entries.update(json.loads((HERE / file).read_text()))
    entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    entries["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    profile = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    hashes = {}
    table = source_table()
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as f:
        if (
            weights.stat().st_size != profile["bytes"]
            or hashlib.file_digest(f, "sha256").hexdigest() != profile["sha256"]
        ):
            raise ValueError("unqualified model")
        asm = ".set kv_cache_fixture,1\n" + (HERE / "embedding_fixture.S").read_text()
        runner = build_linked_runner(elf, Path(tmp), clang, lld, entries, asm, digest)
        for token, pos in CASES:
            heads, vs = expected(f, table, token, pos)
            query = b"".join(h[2] for h in heads[:16])
            packed = b"".join(h[2] for h in heads[16:]) + vs
            hashes[f"{token}/{pos}"] = hashlib.sha256(packed).hexdigest()
            for cpu in ("max", "cortex-a53"):
                callback = partial(observe, packed=packed, query=query)
                case([qemu, "-cpu", cpu, runner], f, token, Path(tmp), pos, callback)
            if pos == 0:
                for fault in REJECTIONS:
                    case(
                        [qemu, "-cpu", "max", runner],
                        f,
                        token,
                        Path(tmp),
                        pos,
                        partial(callback, fault=fault),
                    )
    return {
        "elf_sha256": digest,
        "packed_weights_sha256": profile["sha256"],
        "token_and_position": CASES,
        "cpu": ["max", "cortex-a53"],
        "accepted_calls": 6,
        "cache_words": 6 * 2048,
        "preserved_query_words": 6 * 2048,
        "physical_staging_words_at_attention": 6 * 2048,
        "checked_rejection_guards": list(REJECTIONS),
        "record_sha256": hashes,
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
