#!/usr/bin/env python3
"""Compare the actual linked decoder, including ordinary UTF-8 repair, for each model ID."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from text_token_table import N, actual_tables


def vocabulary():
    table = ROOT / "models/tokenizer"
    return struct.unpack(f"<{N + 1}I", (table / "offsets.bin").read_bytes()), (
        table / "bytes.bin"
    ).read_bytes()


def unresolved_size(raw):
    # Only a suffix that can still become a valid code point remains pending.
    # In particular, ED A0 is already invalid even before a following token.
    for n in range(min(3, len(raw)), 0, -1):
        try:
            raw[-n:].decode("utf-8", errors="strict")
        except UnicodeDecodeError as e:
            if e.start == 0 and e.end == n and e.reason == "unexpected end of data":
                return n
    return 0


def text_oracle(ids, cap, table):
    off, blob = table
    # Decoder repairs malformed UTF-8 across token boundaries; special IDs
    # contribute no bytes. An invalid ID is an error at its point of consumption.
    data = bytearray()
    pending = b""
    for i in ids:
        if 151643 <= i < 151657:
            continue
        if i >= N:
            return 3, b""
        raw = pending + blob[off[i] : off[i + 1]]
        cut = len(raw) - unresolved_size(raw)
        data += raw[:cut].decode("utf-8", errors="replace").encode()
        pending = raw[cut:]
        if len(data) > cap:
            return 2, b""
    data += pending.decode("utf-8", errors="replace").encode()
    return (0, bytes(data)) if len(data) <= cap else (2, b"")


def run(elf, clang, lld, qemu, cpu):
    blob = elf.read_bytes()
    h = hashlib.sha256(blob).hexdigest()
    require(h in IMAGES, "unknown ELF")
    actual_tables(blob)
    table = vocabulary()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        entries = json.loads((HERE / "text-decode-layout.json").read_text())
        runner = build_linked_runner(
            elf,
            path,
            clang,
            lld,
            entries,
            (HERE / "text_all_ids_fixture.S").read_text(),
            h,
        )
        digest = hashlib.sha256()
        good = skipped = invalid = 0
        with subprocess.Popen([qemu, "-cpu", cpu, runner], stdout=subprocess.PIPE) as p:
            try:
                for i in range(151936):
                    err, data = text_oracle([i], 384, table)
                    body = p.stdout.read(416)
                    expected = bytearray([0xA5]) * 416
                    written = len(data)
                    if err:
                        expected[:2] = bytes([1, err])
                        invalid += 1
                    else:
                        expected[0] = 0
                        expected[8:16] = struct.pack("<Q", written)
                        good += 1
                        skipped += int(151643 <= i < 151657)
                    expected[24:408] = data + bytes(384 - written)
                    require(
                        body == expected,
                        f"native result, text, zero tail or canary differs for ID {i}",
                    )
                    digest.update(body)
                require(
                    p.stdout.read(1) == b"" and p.wait(timeout=10) == 0,
                    "native all-ID runner exit",
                )
            finally:
                if p.poll() is None:
                    p.kill()
        return {
            "elf_sha256": h,
            "cpu": cpu,
            "all_model_ids": good + invalid,
            "accepted": good,
            "skipped_special": skipped,
            "invalid_padded": invalid,
            "checked_output_bytes_per_case": 384,
            "observation_sha256": digest.hexdigest(),
        }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for n, v in [
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
        ("cpu", "max"),
    ]:
        p.add_argument("--" + n, default=v)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu, a.cpu), indent=2))
