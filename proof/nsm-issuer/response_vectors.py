"""Inject a successful kernel reply and observe the original musl and service under QEMU."""

import hashlib
import json
import socket
import struct
import subprocess
import tempfile
import time
from pathlib import Path

from response_execution import (
    DESERIALIZED,
    DOCUMENT_SIZE,
    DRIVER_RETURN,
    ENTRY,
    OUTER_RET,
    REPLY_HEADER,
    ATTESTATION,
)
from request_execution import SVC
from wire_vectors import HERE, Guest, build_linked_runner


def write_memory(guest, ptr, data):
    for offset in range(0, len(data), 512):
        part = data[offset : offset + 512]
        if guest.command(f"M{ptr + offset:x},{len(part):x}:" + part.hex()) != "OK":
            raise ValueError("could not supply the synthetic kernel reply")


def read_memory(guest, ptr, length):
    return b"".join(
        guest.memory(ptr + i, min(512, length - i)) for i in range(0, length, 512)
    )


def observe(guest, document, case):
    error_ret = ENTRY + 312
    stops = (
        (ENTRY, SVC, DESERIALIZED, DRIVER_RETURN, OUTER_RET)
        if case == "canonical"
        else (ENTRY, SVC, error_ret)
    )
    for pc in stops:
        guest.breakpoint(pc, True)

    def stop(pc):
        guest.stopped("c")
        regs = guest.registers()
        if regs[32] != pc:
            raise ValueError(f"missing real breakpoint {pc:#x}")
        guest.breakpoint(pc, False)
        return regs

    initial = stop(ENTRY)
    regs = stop(SVC)
    req, n, response, cap = struct.unpack("<4Q", guest.memory(regs[2], 32))
    if (n, cap, regs[8], regs[1]) != (77, 12288, 29, 0xFFFFFFFFC0200A00):
        raise ValueError("unexpected NSM ioctl or buffers")
    data = REPLY_HEADER + document
    if case == "unknown_field":
        data = data.replace(b"document", b"documenz", 1)
    elif case == "truncated":
        data = data[:-1]
    elif case != "canonical":
        raise ValueError("unknown response fixture")
    write_memory(guest, response, data)
    write_memory(guest, regs[2] + 24, struct.pack("<Q", len(data)))
    # A normal kernel return preserves the entry register bank apart from X0.
    bank = bytearray.fromhex(guest.command("g"))
    struct.pack_into("<Q", bank, 0, 0)
    struct.pack_into("<Q", bank, 32 * 8, SVC + 4)
    if guest.command("G" + bank.hex()) != "OK":
        raise ValueError("could not return from the simulated ioctl")
    if case != "canonical":
        regs = stop(error_ret)
        if (
            guest.memory(initial[0] + 4, 1) != b"\x01"
            or guest.memory(initial[8], 9) != bytes([255]) * 8 + b"\x13"
            or regs[31] != initial[31]
            or regs[19:31] != initial[19:31]
            or guest.command("c") != "W01"
        ):
            raise ValueError(
                "bad reply did not poison issuer and return Error::Evidence"
            )
        return "poisoned issuer and Error::Evidence"
    saved = None
    for pc, offset in [(DESERIALIZED, 160), (DRIVER_RETURN, 0)]:
        regs = stop(pc)
        tag, capacity, ptr, size = struct.unpack(
            "<4Q", guest.memory(regs[31] + offset, 32)
        )
        if (
            (tag, capacity, size) != (ATTESTATION, DOCUMENT_SIZE, DOCUMENT_SIZE)
            or ptr in (response, req)
            or (saved is not None and ptr != saved)
            or read_memory(guest, ptr, size) != document
        ):
            raise ValueError("native serde/driver did not retain the complete document")
        saved = ptr
    regs = stop(OUTER_RET)
    descriptor = struct.unpack("<3Q", guest.memory(initial[8], 24))
    if (
        descriptor != (DOCUMENT_SIZE, saved, DOCUMENT_SIZE)
        or regs[31] != initial[31]
        or regs[19:31] != initial[19:31]
        or read_memory(guest, saved, DOCUMENT_SIZE) != document
        or guest.memory(initial[0] + 4, 1) != b"\0"
        or guest.command("c") != "W00"
    ):
        raise ValueError("wrong owned bytes, caller return state or process exit")
    return hashlib.sha256(document).hexdigest()


def run(elf, digest, document, clang, lld, qemu, case="canonical"):
    layout = json.loads((HERE / "layout.json").read_bytes())
    layout["libc_start"] = json.loads((HERE / "wire-layout.json").read_bytes())[
        "nsm_libc_start"
    ]
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exe = build_linked_runner(
            elf,
            folder,
            clang,
            lld,
            layout,
            (HERE / "response_fixture.S").read_text(),
            digest,
        )
        endpoint = folder / "gdb.sock"
        with subprocess.Popen([qemu, "-g", str(endpoint), str(exe)]) as child:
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
                        observed = observe(Guest(stream), document, case)
                if child.wait(timeout=30) != (0 if case == "canonical" else 1):
                    raise ValueError("QEMU fixture failed")
            finally:
                if child.poll() is None:
                    child.kill()
    return observed
