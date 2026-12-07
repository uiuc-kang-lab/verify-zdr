#!/usr/bin/env python3
"""Check complete softmax arrays and all six exponential branches in the original service."""

import argparse
import hashlib
import json
from pathlib import Path
import random
import socket
import struct
import subprocess
import tempfile
import time

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from norm_call_vectors import memory, stop_at
from softmax_reference import source_exp, source_softmax
from softmax_scalar import START, END, DELTA, f32, require


def cases():
    rng = random.Random(0x5F3C)
    for n in (1, 2, 7, 8, 9, 15, 16, 17, 33, 257, 2048):
        yield 0, [f32(rng.uniform(-130.0, 4.0)) for _ in range(n)]
    for seq in (
        [0x80000000, 0, 1, 0x80000001] * 3,
        [0x7FC00001, 0x3F800000],
        [0xFF800123, 0x7F7FFFFF, 0xFF7FFFFF],
        [0, 0x7F800000],
        [0xFF800000] * 9,
    ):
        yield 0, seq
    selected = {0, 0x80000000, 0x7FC12345, 0xFF800001, 0x7F800000, 0xFF800000, 1, 0x80000001}
    for x in (
        -103.97208404541016,
        -103.5,
        -88.1,
        -87.4,
        -0.34657359,
        0.34657359,
        87.5,
        88.5,
        88.72283935546875,
    ):
        bits = f32(x)
        selected.update((bits - 1, bits, bits + 1))
    for x in sorted(selected):
        yield 1, [x]


def observe(runner, qemu, cpu, dn, mode, scores, directory):
    expected = source_softmax(scores, dn) if mode == 0 else [source_exp(scores[0], dn)]
    addr = directory / "softmax.sock"
    addr.unlink(missing_ok=True)
    with tempfile.TemporaryFile() as payload:
        payload.write(struct.pack(f"<{3 + len(scores)}I", mode, len(scores), dn << 25, *scores))
        payload.seek(0)
        with subprocess.Popen(
            [qemu, "-cpu", cpu, "-g", str(addr), runner],
            stdin=payload,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        ) as proc:
            try:
                with socket.socket(socket.AF_UNIX) as conn:
                    conn.settimeout(10)
                    for _ in range(300):
                        try:
                            conn.connect(str(addr))
                            break
                        except (FileNotFoundError, ConnectionRefusedError):
                            if proc.poll() is not None:
                                raise ValueError(proc.stderr.read().decode())
                            time.sleep(0.01)
                    else:
                        raise TimeoutError("QEMU socket did not open")
                    init = stop_at(conn, START if mode == 0 else DELTA)
                    base = init[5]
                    pre = memory(conn, base - 4, 8 + 4 * len(scores))
                    require(
                        pre[4:-4] == struct.pack(f"<{len(scores)}I", *scores), "wrong score input"
                    )
                    final = stop_at(conn, END if mode == 0 else 0xB3B1E8)
                    actual = memory(conn, base - 4, len(pre))
                    require(
                        actual == pre[:4] + struct.pack(f"<{len(expected)}I", *expected) + pre[-4:]
                        and init[31] == final[31],
                        f"{cpu}, DN={dn}, mode={mode}, inputs={scores[:4]} yield different output or frame",
                    )
            finally:
                proc.kill()
                proc.wait()


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unexpected ELF")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        runner = build_linked_runner(
            elf,
            directory,
            clang,
            lld,
            json.loads((HERE / "attention-layout.json").read_text()),
            (HERE / "softmax_range_fixture.S").read_text(),
            digest,
        )
        counts = {}
        for cpu in ("max", "cortex-a53"):
            for dn in (0, 1):
                cnt = [0, 0]
                words = 0
                for mode, scores in cases():
                    observe(runner, qemu, cpu, dn, mode, scores, directory)
                    cnt[mode] += 1
                    words += len(scores)
                counts[f"{cpu}_DN_{dn}"] = dict(
                    softmax_arrays=cnt[0], separate_exponentials=cnt[1], words=words
                )
    return dict(elf_sha256=digest, observations=counts)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
