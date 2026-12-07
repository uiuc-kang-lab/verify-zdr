"""Replay the measured worker's selection and installation of Noise primitives."""
import argparse
import hashlib
import json
import re
import struct
import subprocess
from pathlib import Path

from entropy import HERE, Machine, STACK
from sha256_digest import IV

# Allocator entry, layout, and dispatch table in constructor order.
BOXES = (
    (0x1d148, 8, 4, 0x9acad8),
    (0x1d160, 64, 1, 0x9ae8f8),
    (0x1d148, 112, 8, 0x9ae958),
    (0x1d160, 32, 1, 0x9aea08),
)


def replay(raw, relocations, heap):
    machine = Machine(raw)
    phoff = struct.unpack_from("<Q", raw, 32)[0]
    stride, count = struct.unpack_from("<HH", raw, 54)
    for index in range(count):
        kind, _, offset, va, _, size, _, _ = struct.unpack_from(
            "<II6Q", raw, phoff + index * stride)
        if kind == 1:
            if va != offset:
                raise ValueError("instruction fetch requires identity-mapped file offsets")
            machine.cpu.setConcreteMemoryAreaValue(va, raw[offset:offset + size])
    for slot, target in relocations:
        machine.put(slot, 8, target)

    base = STACK - 8
    machine.setreg("rsp", base)
    pc = 0x14789
    allocations = []
    descriptor = None
    for _ in range(600):
        if pc == 0x1480e:
            break
        if pc == 0x21700:
            # Successful NSM open. Only the low 32 bits carry the descriptor.
            pc = machine.ret()
            descriptor = machine.a.extract(31, 0, machine.cpu.getRegisterAst(machine.r.rax))
            value = machine.a.zx(32, descriptor)
            machine.cpu.assignSymbolicExpressionToRegister(
                machine.cpu.newSymbolicExpression(value), machine.r.rax)
        elif pc in (0x1d148, 0x1d160):
            index = len(allocations)
            layout = pc, machine.get("rdi"), machine.get("rsi")
            if index >= len(BOXES) or layout != BOXES[index][:3]:
                raise ValueError("unexpected provider allocation")
            address = heap + index * 256
            allocations.append(address)
            for i in range(layout[1]):
                if pc == 0x1d160:
                    machine.put(address+i, 1, 0)
                else:
                    machine.arbitrary(address+i)
            pc = machine.ret()
            machine.setreg("rax", address)
        else:
            pc = machine.step(pc)
    else:
        raise ValueError("worker did not accept the resolved primitives")

    if len(allocations) != 4 or descriptor is None:
        raise ValueError("missing provider")
    def installed(start):
        for index, (address, specification) in enumerate(zip(allocations, BOXES)):
            slot = start + 16 * index
            pair = (machine.fixed(machine.mem(slot, 8)), machine.fixed(machine.mem(slot+8, 8)))
            if pair != (address, specification[3]):
                raise ValueError("wrong installed provider")

    installed(base + 0x228)
    installed(base + 0x60)
    rng, dh, digest, cipher = allocations
    machine.require(machine.mem(rng, 4) == descriptor, "wrong NSM descriptor")
    if machine.fixed(machine.mem(rng+4)) != 0:
        raise ValueError("wrong initial RNG state")
    for address, expected in ((dh, bytes(64)), (cipher, bytes(32)),
                              (digest, struct.pack("<8I", *IV) + bytes(73))):
        actual = bytes(machine.fixed(machine.mem(address+i)) for i in range(len(expected)))
        if actual != expected:
            raise ValueError("wrong initial primitive state")

    # On a complete challenge and a matching configuration digest the worker
    # calls keypair with the same 64 bytes. Summarize the I/O and digest calls
    # using only their successful output and SysV register-clobber contracts.
    for _ in range(160):
        if pc == 0x4f700:
            if machine.get("rsi") != base + 0x60:
                raise ValueError("wrong static keypair provider address")
            installed(machine.get("rsi"))
            return
        if pc == 0x1b3c0:
            out, challenge = machine.get("rdi"), machine.get("rdx")
            if (out, challenge, machine.get("rcx"), machine.get("r8")) != (base+0x228, base+0xd0, 32, 32):
                raise ValueError("unexpected challenge buffer")
            for i in range(32):
                machine.arbitrary(challenge+i)
            machine.put(out, 1, 0)
            machine.put(out+8, 8, 32)
            pc = machine.ret()
        elif pc in (0x65c80, 0x1cd60):
            size = 106 if pc == 0x65c80 else 32
            out = machine.get("rdi")
            for i in range(size):
                machine.arbitrary(out+i)
            pc = machine.ret()
        elif pc == 0x1b9f0:
            pc = machine.ret()
            machine.setreg("rax", 1)
        else:
            pc = machine.step(pc)
    raise ValueError("worker did not call static keypair")


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    measured = json.loads((HERE / "image-evidence.json").read_bytes())
    if digest != measured["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    listing = subprocess.check_output(["readelf", "-rW", service], text=True)
    relocations = []
    for line in listing.splitlines():
        if "R_X86_64_" in line:
            fields = re.fullmatch(r"\s*([\da-f]+)\s+[\da-f]+\s+R_X86_64_RELATIVE\s+([\da-f]+)\s*", line)
            if fields is None:
                raise ValueError("unsupported relocation")
            relocations.append(tuple(int(value, 16) for value in fields.groups()))
    for heap in (0x53000000, 0x72130008):
        replay(raw, relocations, heap)
    rejected = []
    for offset, original, replacement, reason in (
        (0xba7e0, 0x67, 0x66, "wrong initial primitive state"),
        (0x4f6cf, 0x28, 0x38, "wrong installed provider"),
    ):
        if raw[offset] != original:
            raise ValueError("changed mutation origin")
        changed = raw[:offset] + bytes([replacement]) + raw[offset+1:]
        try:
            replay(changed, relocations, 0x53000000)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError("accepted changed constructor")
        rejected.append(hex(offset))
    return {"service_sha256": digest, "worker_entry": "0x14789", "keypair_entry": "0x4f700",
            "rejected_changes": rejected,
            "provider_tables": [hex(box[3]) for box in BOXES],
            "allocation_layouts": [list(box[1:3]) for box in BOXES],
            "inputs_sha256": {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                              for name in ("primitive_constructor.py", "entropy.py", "sha256_digest.py",
                                           "image-evidence.json")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    print(json.dumps(check(parser.parse_args().service), indent=2))
