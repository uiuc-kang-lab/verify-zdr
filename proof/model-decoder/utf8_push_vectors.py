#!/usr/bin/env python3
"""Run the complete linked push with saved UTF-8 state and check against Python's strict scalar decoder."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT
from check_utf8_byte_step import PUSH_LAYOUT
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require


def single_byte_ids():
    table = ROOT / "models/tokenizer"
    offsets = list(struct.iter_unpack("<I", (table / "offsets.bin").read_bytes()))
    raw = (table / "bytes.bin").read_bytes()
    ids = {}
    for i, ((lo,), (hi,)) in enumerate(zip(offsets, offsets[1:])):
        if hi == lo + 1 and not 151643 <= i < 151657:
            ids[raw[lo]] = i
    require(len(ids) == 256, "missing a one-byte ordinary token")
    return ids


def repaired_step(raw):
    # Find the longest suffix that can still become a valid Unicode scalar.
    # Python's incremental decoder can defer an already invalid ED A0 prefix.
    # Strict final decoding reports that prefix as invalid immediately.
    for start in range(len(raw)):
        suffix = raw[start:]
        try:
            suffix.decode("utf-8", errors="strict")
        except UnicodeDecodeError as error:
            if (
                error.start == 0
                and error.end == len(suffix)
                and error.reason == "unexpected end of data"
            ):
                return raw[:start].decode("utf-8", errors="replace").encode(), suffix
    return raw.decode("utf-8", errors="replace").encode(), b""


def vectors():
    ids = single_byte_ids()
    # Inclusive bounds and neighbouring ordinary lead classes, plus low and
    # high continuation bytes in multi-byte states.
    prefixes = [
        "",
        "c2",
        "df",
        "e0",
        "e1",
        "ec",
        "ed",
        "ee",
        "ef",
        "f0",
        "f1",
        "f3",
        "f4",
        "e0a0",
        "e0bf",
        "ed80",
        "ed9f",
        "efbf",
        "f090",
        "f0bf",
        "f180",
        "f48f",
        "f09080",
        "f0bfbf",
        "f180bf",
        "f48f80",
        "f48fbf",
    ]
    data = bytearray()
    expected = bytearray()
    cases = 0
    for h in prefixes:
        pending = bytes.fromhex(h)
        for byte in range(256):
            require(repaired_step(pending) == (b"", pending), "illegal fixture state")
            emit, saved = repaired_step(pending + bytes([byte]))
            for cap in sorted({0, 6, len(emit), max(0, len(emit) - 1)}):
                data += struct.pack("<I4sII", len(pending), pending, ids[byte], cap)
                record = bytearray([0xA5]) * 64
                overflow = len(emit) > cap
                kept = b"" if overflow else saved
                record[24:36] = struct.pack("<Q4s", len(kept), kept)
                if overflow:
                    record[:2] = bytes([1, 2])
                    record[48 : 48 + cap] = bytes(cap)
                else:
                    record[0] = 0
                    record[8:16] = struct.pack("<Q", len(emit))
                    record[48 : 48 + cap] = emit.ljust(cap, b"\x00")
                expected += record
                cases += 1
    return data, expected, cases, len(prefixes)


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown ELF")
    data, wanted, cases, prefixes = vectors()
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            {"token_push": PUSH_LAYOUT},
            (HERE / "utf8_push_fixture.S").read_text(),
            h,
        )
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            p = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=data,
                capture_output=True,
                timeout=60,
                check=True,
            )
            if p.stdout != wanted:
                index = next(
                    (i for i, (x, y) in enumerate(zip(p.stdout, wanted)) if x != y),
                    min(len(p.stdout), len(wanted)),
                )
                raise ValueError(
                    f"push result, decoder state, output or canary differs at case {index // 64}, offset {index % 64}"
                )
            profiles[cpu] = cases
    return dict(
        elf_sha256=h,
        profiles=profiles,
        legal_initial_prefixes=prefixes,
        all_byte_values=256,
        observation_sha256=hashlib.sha256(wanted).hexdigest(),
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path)
    for name, d in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        cli.add_argument("--" + name, default=d)
    a = cli.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
