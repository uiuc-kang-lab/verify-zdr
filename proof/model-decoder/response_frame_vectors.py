#!/usr/bin/env python3
"""Compare the original frame writer's bytes across a real inherited stream socket."""

import argparse
import hashlib
import json
import socket
import struct
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_response_frame import ENTRIES
from embedding_vectors import build_linked_runner


def run_profile(qemu, cpu, guest):
    outbound, view = socket.socketpair()
    broken, closed = socket.socketpair()
    closed.close()
    ncases = 0
    with outbound, view, broken:
        view.settimeout(120)
        test_input = bytearray()
        wire = bytearray()
        want = bytearray()
        for n in (
            0,
            1,
            2,
            3,
            4,
            15,
            16,
            25,
            26,
            35,
            47,
            48,
            63,
            64,
            127,
            128,
            255,
            256,
            257,
            4095,
            4096,
            16385,
            32768,
            61465,
            61466,
        ):
            body = (hashlib.sha256(struct.pack("<I", n)).digest() * ((n + 31) // 32))[
                :n
            ]
            for limit in sorted({61466, n, max(n - 1, 0)}):
                send = 0 < n <= limit
                test_input.extend(
                    struct.pack("<qQQ", outbound.fileno(), n, limit) + body
                )
                want.extend(struct.pack("<I", 255 if send else 4))
                if send:
                    wire.extend(n.to_bytes(4, "big") + body)
                ncases += 1
        for fd in (-1, broken.fileno()):
            test_input.extend(struct.pack("<qQQ", fd, 3, 61466) + b"abc")
            want.extend(struct.pack("<I", 3))
            ncases += 1

        def receive():
            chunks = []
            while data := view.recv(787):
                chunks.append(data)
            return b"".join(chunks)

        with ThreadPoolExecutor(max_workers=1) as pool:
            fut = pool.submit(receive)
            process = subprocess.Popen(
                [qemu, "-cpu", cpu, guest],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                pass_fds=(outbound.fileno(), broken.fileno()),
            )
            outbound.close()
            try:
                stdout, stderr = process.communicate(
                    struct.pack("<Q", ncases) + test_input, timeout=120
                )
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()
            if process.returncode or stdout != want:
                differences = [
                    (i, a[0], b[0])
                    for i, (a, b) in enumerate(
                        zip(
                            struct.iter_unpack("<I", stdout),
                            struct.iter_unpack("<I", want),
                        )
                    )
                    if a != b
                ]
                raise ValueError(
                    f"{cpu}: exit {process.returncode}, {len(stdout)} of {len(want)} return bytes, mismatches {differences[:4]} {stderr}"
                )
            observed = fut.result(timeout=120)
    if observed != wire:
        raise ValueError("stream peer received different bytes")
    return {
        "native_calls": ncases,
        "wire_bytes": len(wire),
        "wire_sha256": hashlib.sha256(observed).hexdigest(),
        "native_return_sha256": hashlib.sha256(stdout).hexdigest(),
    }


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    if h not in IMAGES:
        raise ValueError("unknown service ELF")
    addr, n, symbol, digest = ENTRIES["frame"]
    entry = {"pc": hex(addr), "bytes": n, "symbol": symbol, "sha256": digest}
    with tempfile.TemporaryDirectory() as tmp:
        guest = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            {"frame": entry},
            (HERE / "response_frame_fixture.S").read_text(),
            h,
        )
        return {
            "elf_sha256": h,
            "profiles": {
                cpu: run_profile(qemu, cpu, guest) for cpu in ("max", "cortex-a53")
            },
        }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for key, exe in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + key, default=exe)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
