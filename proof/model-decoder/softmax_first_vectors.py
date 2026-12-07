#!/usr/bin/env python3
"""Observe the actual linked first-position softmax, including NaN and infinity paths."""

import argparse
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from norm_call_vectors import stop_at, memory
from softmax_scalar import END, INF, QNAN, START, magnitude, require

CASES = (
    0,
    0x80000000,
    1,
    0x80000001,
    0x007FFFFF,
    0x00800000,
    0x3F800000,
    0x7F7FFFFF,
    0xFF7FFFFF,
    INF,
    0xFF800000,
    0x7FC00001,
    0x7F800001,
    0xFF800123,
)


def observe(runner, cpu, qemu, directory, bits, dn):
    addr = directory / "softmax.sock"
    addr.unlink(missing_ok=True)
    with subprocess.Popen(
        [qemu, "-cpu", cpu, "-g", str(addr), runner],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as proc:
        try:
            proc.stdin.write(struct.pack("<2I", bits, dn << 25))
            proc.stdin.close()
            with socket.socket(socket.AF_UNIX) as conn:
                conn.settimeout(10)
                for _ in range(200):
                    try:
                        conn.connect(str(addr))
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        if proc.poll() is not None:
                            raise ValueError(proc.stderr.read().decode())
                        time.sleep(0.01)
                else:
                    raise TimeoutError("QEMU did not open the fixture socket")
                before = stop_at(conn, START)
                frame = memory(conn, before[31], 128)
                require(
                    before[5] == before[31] + 80 and struct.unpack_from("<I", frame, 80)[0] == bits,
                    "wrong initial score address or bits",
                )
                expected = bytearray(frame)
                struct.pack_into("<I", expected, 80, QNAN if magnitude(bits) >= INF else 0x3F800000)
                after = stop_at(conn, END)
                preserved = [i for i in range(32) if i not in (8, 9, 10, 13, 14)]
                require(
                    all(before[i] == after[i] for i in preserved)
                    and memory(conn, after[31], 128) == expected,
                    f"{cpu}, {bits:#x}, DN={dn}: wrong probability, frame or register",
                )
        finally:
            proc.kill()
            proc.wait()


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service ELF")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        runner = build_linked_runner(
            elf,
            path,
            clang,
            lld,
            json.loads((HERE / "attention-layout.json").read_text()),
            (HERE / "softmax_first_fixture.S").read_text(),
            digest,
        )
        counts = {}
        for cpu in ("max", "cortex-a53"):
            for dn in (0, 1):
                for bits in CASES:
                    observe(runner, cpu, qemu, path, bits, dn)
                counts[f"{cpu}_DN_{dn}"] = len(CASES)
    return dict(elf_sha256=digest, position=0, cases=[hex(v) for v in CASES], observations=counts)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
