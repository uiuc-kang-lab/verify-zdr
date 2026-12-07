"""Run real musl and both sides of each native length transition under QEMU."""

import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

from request_execution import SVC
from response_execution import (
    ATTESTATION,
    DESERIALIZED,
    DRIVER_RETURN,
    ENTRY,
    OUTER_RET,
)
from response_vectors import read_memory, write_memory
from wire_vectors import Guest, HERE, build_linked_runner


def observe(guest, n):
    def stop(pc):
        guest.breakpoint(pc, True)
        guest.stopped("c")
        regs = guest.registers()
        if regs[32] != pc:
            raise ValueError(f"missing breakpoint at {pc:#x}")
        guest.breakpoint(pc, False)
        return regs

    original = stop(ENTRY)
    regs = stop(SVC)
    req, req_size, response, capacity = struct.unpack("<4Q", guest.memory(regs[2], 32))
    if (req_size, capacity, regs[1], regs[8]) != (77, 12288, 0xFFFFFFFFC0200A00, 29):
        raise ValueError("unexpected ioctl arguments")
    doc = bytes((i * 73 + (i >> 7) * 31 + n) % 256 for i in range(n))
    # Encode independently of the symbolic header builder.
    arg = (
        bytes([0x40 | n])
        if n < 24
        else (struct.pack(">BB", 0x58, n) if n <= 255 else struct.pack(">BH", 0x59, n))
    )
    wire = bytes.fromhex("a16b4174746573746174696f6ea168646f63756d656e74") + arg + doc
    write_memory(guest, response, wire)
    write_memory(guest, regs[2] + 24, struct.pack("<Q", len(wire)))
    bank = bytearray.fromhex(guest.command("g"))
    struct.pack_into("<Q", bank, 0, 0)
    struct.pack_into("<Q", bank, 32 * 8, SVC + 4)
    if guest.command("G" + bank.hex()) != "OK":
        raise ValueError("could not supply successful kernel return")
    saved = None
    for pc, offset in ((DESERIALIZED, 160), (DRIVER_RETURN, 0)):
        regs = stop(pc)
        tag, cap, ptr, size = struct.unpack("<4Q", guest.memory(regs[31] + offset, 32))
        if (
            (tag, cap, size) != (ATTESTATION, n, n)
            or (n == 0 and ptr != 1)
            or (n and ptr in (0, req, response))
            or (saved is not None and ptr != saved)
            or read_memory(guest, ptr, n) != doc
        ):
            raise ValueError("wrong native decoded tag, owned descriptor or bytes")
        saved = ptr
    regs = stop(OUTER_RET)
    if (
        struct.unpack("<3Q", guest.memory(original[8], 24)) != (n, saved, n)
        or regs[19:32] != original[19:32]
        or guest.memory(original[0] + 4, 1) != bytes(1)
        or read_memory(guest, saved, n) != doc
        or guest.command("c") != "W00"
    ):
        raise ValueError("wrong issuer result or caller state")
    return hashlib.sha256(doc).hexdigest()


def run(elf, digest, clang, lld, qemu):
    sizes = (0, 1, 23, 24, 128, 129, 144, 145, 255, 256, 12262)
    layout = json.loads((HERE / "layout.json").read_bytes())
    layout["libc_start"] = json.loads((HERE / "wire-layout.json").read_bytes())[
        "nsm_libc_start"
    ]
    fixture = (HERE / "response_fixture.S").read_text()
    if fixture.count("mov x10, #4396") != 1:
        raise ValueError("unexpected fixture length check")
    results = {}
    for n in sizes:
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            runner = build_linked_runner(
                elf,
                folder,
                clang,
                lld,
                layout,
                fixture.replace("mov x10, #4396", f"mov x10, #{n}"),
                digest,
            )
            endpoint = folder / "qemu.sock"
            with subprocess.Popen([qemu, "-g", str(endpoint), str(runner)]) as child:
                try:
                    deadline = time.monotonic() + 20
                    while not endpoint.exists():
                        if child.poll() is not None or time.monotonic() >= deadline:
                            raise RuntimeError("QEMU debugger did not start")
                        time.sleep(0.02)
                    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
                        conn.settimeout(60)
                        conn.connect(str(endpoint))
                        with conn.makefile("rwb") as stream:
                            results[str(n)] = observe(Guest(stream), n)
                    if child.wait(timeout=30) != 0:
                        raise ValueError("guest did not return success")
                finally:
                    if child.poll() is None:
                        child.kill()
    return results
