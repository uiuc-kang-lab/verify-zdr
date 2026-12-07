#!/usr/bin/env python3
"""Observe the candidate's unmodified attestation writer and ioctl under QEMU."""
import argparse
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments/static-sha256"))
from check_primitive_vectors import build_linked_runner, proof

CAPACITIES = (0, 8, 8, 16, 16, 16, 32, 32, 64, 64, 64, 128, 128, 128)


def writes(binding):
    return (b"\xa1", b"\x6b", b"Attestation", b"\xa3", b"\x69", b"user_data",
            b"\x58\x20", binding, b"\x65", b"nonce", b"\xf6", b"\x6a", b"public_key", b"\xf6")


class Guest:
    """The small subset of the GDB remote protocol used for read-only observation."""

    def __init__(self, stream):
        self.stream = stream

    def command(self, data):
        body = data.encode("ascii")
        self.stream.write(b"$" + body + b"#" + f"{sum(body) % 256:02x}".encode())
        self.stream.flush()
        if self.stream.read(2) != b"+$":
            raise ValueError("QEMU dropped its debugger connection")
        reply = bytearray()
        while True:
            char = self.stream.read(1)
            if char == b"#":
                break
            if not char:
                raise ValueError("short QEMU debugger reply")
            reply.extend(char)
        if int(self.stream.read(2), 16) != sum(reply) % 256:
            raise ValueError("QEMU debugger reply checksum mismatch")
        self.stream.write(b"+")
        self.stream.flush()
        return reply.decode("ascii")

    def memory(self, address, size):
        data = bytes.fromhex(self.command(f"m{address:x},{size:x}"))
        if len(data) != size:
            raise ValueError("short guest memory read")
        return data

    def breakpoint(self, address, enabled):
        if self.command(f"{'Z' if enabled else 'z'}0,{address:x},4") != "OK":
            raise ValueError("QEMU did not accept the breakpoint")

    def stopped(self, command):
        reply = self.command(command)
        if not reply.startswith("T05"):
            raise ValueError(f"expected guest breakpoint or step, received {reply}")

    def registers(self):
        return struct.unpack_from("<33Q", bytes.fromhex(self.command("g")))

    def next_pc(self, address):
        self.breakpoint(address, False)
        self.stopped("s")
        self.breakpoint(address, True)


def observed_public_key_entry(guest, field, serializer, prefix):
    guest.breakpoint(field, True)
    guest.stopped("c")
    r = guest.registers()
    arguments = (field, r[31] + 96, r[31] + 48, 0x5ef6aa, 10, serializer + 928)
    if (r[32], r[0], r[1], r[2], r[3], r[30]) != arguments:
        raise ValueError("wrong native public_key field arguments or return address")
    serializer_object, index = struct.unpack("<QI", guest.memory(r[1], 12))
    vec, mode = struct.unpack("<QB", guest.memory(serializer_object, 9))
    capacity, buffer, used = struct.unpack("<3Q", guest.memory(vec, 24))
    if (index, mode, capacity, used) != (2, 0, 128, 65) or guest.memory(r[4], 8) != b"\xff" * 8:
        raise ValueError("wrong native public_key field index, mode, capacity, length or None tag")
    frame = r[31] - 288
    writable = [(frame, 288), (vec, 24), (buffer, capacity), (r[1], 12), (r[0], 8)]
    read_only = [(field, 632), (0xb393c8, 296), (0xb39fc0, 148), (0xb8d220, 188),
                 (serializer_object, 9), (r[4], 8), (r[2], 10), (0x5ef84d, 1)]
    if frame < 0 or frame % 16 or any(start + size >= 2**64 for start, size in writable):
        raise ValueError("unaligned or wrapping native public_key field layout")
    for position, (start, size) in enumerate(writable):
        for other, length in writable[position + 1:] + read_only:
            if start < other + length and other < start + size:
                raise ValueError("overlapping native public_key field buffers or code")
    if guest.memory(buffer, used) != prefix:
        raise ValueError("wrong canonical prefix on entry to the final field")
    guest.breakpoint(field, False)
    return r[31]


def observed_final_field(guest, field, serializer, driver):
    address = field + 428
    guest.breakpoint(address, True)
    guest.stopped("c")
    r = guest.registers()
    stack = r[31]
    if (r[32], r[19], r[20], r[29]) != (address, stack + 256, stack + 208, stack + 96):
        raise ValueError("wrong live final-field frame")
    slots = {64: 2**64 - 1, 96: stack + 288, 104: serializer + 928, 120: 0xffffffff,
             152: stack + 496, 288: stack + 576, 296: driver + 88, 432: 128, 448: 77}
    if any(int.from_bytes(guest.memory(stack + offset, 8), "little") != value for offset, value in slots.items()):
        raise ValueError("wrong saved final-field or serializer return state")
    if int.from_bytes(guest.memory(stack + 216, 4), "little") != 2:
        raise ValueError("wrong index for the final field")
    guest.breakpoint(address, False)
    return stack


def observed_driver(guest, driver, binding, prefix, field_frame):
    all_ones = (1 << 64) - 1

    def at(offset):
        address = driver + offset
        guest.stopped("c")
        regs = guest.registers()
        if regs[32] != address:
            raise ValueError(f"missing driver instruction at offset {offset}")
        return regs

    r = at(88)
    stack, original = r[31], r[22]
    cap, request, length = struct.unpack("<3Q", guest.memory(stack + 96, 24))
    original_cap, source = struct.unpack("<2Q", guest.memory(original, 16))
    if (cap, length, original_cap) != (128, 77, 32) or guest.memory(source, 32) != binding:
        raise ValueError("wrong original binding or completed serializer Vec")
    if (r[29] != stack + 240 or guest.memory(stack + 160, 8) != b"\xff" * 8
            or guest.memory(request, length) != prefix):
        raise ValueError("wrong serializer success or bytes at native return")
    if stack != field_frame + 336 or int.from_bytes(guest.memory(field_frame + 216, 4), "little") != 3:
        raise ValueError("final field did not advance through both serializer returns")
    guest.next_pc(driver + 88)

    r = at(164)
    if r[:3] != (source, 32, 1):
        raise ValueError("wrong original binding deallocation")
    guest.next_pc(driver + 164)

    r = at(168)
    if (r[19], r[20], r[22], r[23], r[24]) != (128, request, original, 0xffffffff, 77):
        raise ValueError("wrong preserved driver layout after binding deallocation")
    for offset in (24, 48):
        if int.from_bytes(guest.memory(original + offset, 8), "little") != all_ones:
            raise ValueError("wrong absent Option sentinel")
    guest.next_pc(driver + 168)

    r = at(320)
    if r[:2] != (12288, 1):
        raise ValueError("wrong response allocation size or alignment")
    guest.next_pc(driver + 320)
    r = at(324)
    if r[0] == 0 or (r[20], r[23], r[24]) != (request, 0xffffffff, 77):
        raise ValueError("wrong allocation return or preserved request")
    guest.next_pc(driver + 324)
    return request, r[0]


def observe(guest, writer, field, serializer, driver, svc, cases):
    guest.breakpoint(writer, True)
    guest.breakpoint(svc, True)
    for offset in (88, 164, 168, 320, 324):
        guest.breakpoint(driver + offset, True)
    evidence = hashlib.sha256()
    for shift in range(cases):
        binding = bytes((shift + i) % 256 for i in range(32))
        prefix = bytearray()
        field_entry_stack = None
        for piece, capacity in zip(writes(binding), CAPACITIES, strict=True):
            if len(prefix) == 65:
                field_entry_stack = observed_public_key_entry(guest, field, serializer, prefix)
            guest.stopped("c")
            r = guest.registers()
            if r[32] != writer:
                raise ValueError(f"case {shift}, after {len(prefix)} bytes: missed writer entry")
            cap, base, used = struct.unpack("<3Q", guest.memory(r[0], 24))
            if (cap, used, r[2]) != (capacity, len(prefix), len(piece)):
                raise ValueError(f"case {shift}, after {len(prefix)} bytes: wrong Vec layout or append length")
            if (used and guest.memory(base, used) != prefix) or guest.memory(r[1], r[2]) != piece:
                raise ValueError(f"case {shift}, after {len(prefix)} bytes: wrong existing prefix or new bytes")
            prefix.extend(piece)
            guest.next_pc(writer)
        field_frame = observed_final_field(guest, field, serializer, driver)
        if field_entry_stack != field_frame + 160:
            raise ValueError("wrong stack change across the final field")
        encoded, allocated = observed_driver(guest, driver, binding, prefix, field_frame)
        guest.stopped("c")
        r = guest.registers()
        if (r[32], r[8], r[0], r[1]) != (svc, 29, 0xffffffffffffffff, 0xffffffffc0200a00):
            raise ValueError(f"case {shift}: wrong system call boundary")
        request, size, response, space = struct.unpack("<4Q", guest.memory(r[2], 32))
        if (request, size, response, space) != (encoded, 77, allocated, 12288):
            raise ValueError(f"case {shift}: wrong ioctl iovec")
        actual = guest.memory(request, size)
        if actual != prefix:
            raise ValueError(f"case {shift}: syscall bytes differ from the completed request")
        evidence.update(actual)
        if shift + 1 < cases:
            guest.next_pc(svc)
    return evidence.hexdigest()


def run(artifact, clang, lld, qemu, expected=proof.prepare_reset.RECORDED):
    layout = json.loads((HERE / "layout.json").read_text())
    layout.update(json.loads((HERE / "wire-layout.json").read_text()))
    layout["libc_start"] = layout.pop("nsm_libc_start")
    writer = int(layout["nsm_write_all"]["pc"], 16)
    field = int(layout["nsm_field"]["pc"], 16)
    serializer = int(layout["nsm_serialize"]["pc"], 16)
    driver = int(layout["nsm_driver"]["pc"], 16)
    svc = int(layout["nsm_ioctl"]["pc"], 16) + 48
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        runner = build_linked_runner(artifact, folder, clang, lld, layout, (HERE / "wire_fixture.S").read_text(), expected)
        endpoint = folder / "gdb.sock"
        with subprocess.Popen([qemu, "-g", str(endpoint), str(runner)]) as child:
            try:
                deadline = time.monotonic() + 20
                while not endpoint.exists():
                    if child.poll() is not None or time.monotonic() >= deadline:
                        raise RuntimeError("QEMU did not start its Unix debugger socket")
                    time.sleep(0.02)
                with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as connection:
                    connection.settimeout(30)
                    connection.connect(str(endpoint))
                    with connection.makefile("rwb") as stream:
                        guest = Guest(stream)
                        digest = observe(guest, writer, field, serializer, driver, svc, 256)
                        guest.breakpoint(svc, False)
                        if guest.command("c") != "W00":
                            raise ValueError("fixture did not return success after the final ioctl error")
                if child.wait(timeout=30) != 0:
                    raise ValueError("QEMU failed")
            finally:
                if child.poll() is None:
                    child.kill()
    return digest


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path)
    cli.add_argument("--clang", default="clang")
    cli.add_argument("--lld", default="ld.lld")
    cli.add_argument("--qemu", default="qemu-aarch64")
    args = cli.parse_args()
    print("256 complete 77-byte requests and 3584 Vec writes checked, request transcript SHA-256",
          run(args.elf, args.clang, args.lld, args.qemu))
