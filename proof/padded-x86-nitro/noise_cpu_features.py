"""Verify CPU feature detection used by the measured x86 Noise implementation."""
import argparse
import ctypes
import hashlib
import json
import re
import subprocess
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, STATE, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run
from native_noise_flights import flights, measured_image
from noise_handshake import READ, WRITE
from sha256_blocks import START
from snow_sha256 import context, returned

# Entry, end, CPUID(7,0) helper, feature byte, optional XGETBV helper.
CHACHA = (0xb710, 0xb768, 0x55130, 0x9b2028, 0x55120)
POLY = (0xb770, 0xb7c8, 0x56c00, 0x9b2029, 0x56bf0)
SHA = (0xb830, 0xb874, 0x60920, 0x9b202b, None)


def initializer(raw, spec, xsave_flags=None):
    entry, end, cpuid, cache, xgetbv = spec
    machine, saved = context(raw)
    ast = machine.a
    if raw[cache] != 255:
        raise ValueError("unexpected initial cache value")
    machine.put(cache, 1, raw[cache])
    regions = [(entry, end), (cpuid, cpuid+0x1b), (cpuid+0x20, cpuid+0x3b)]
    writes = ((STACK-0x40, STACK), (cache, cache+1))
    words = {}
    pc = entry
    for leaf, site in ((1, cpuid+0x2a), (7, cpuid+0xa)):
        run(machine, pc, site, regions, writes)
        if raw[site:site+2] != bytes.fromhex("0fa2") or (machine.get("eax"), machine.get("ecx")) != (leaf, 0):
            raise ValueError("wrong CPUID instruction or leaf")
        for name in ("rax", "rbx", "rcx", "rdx"):
            word = ast.variable(machine.cpu.newSymbolicVariable(32))
            if leaf == 1 and name == "rcx" and xsave_flags is not None:
                word = (word & 0xf3ffffff) | (xsave_flags << 26)
            words[leaf, name] = word
            set_reg(machine, name, ast.zx(32, word))
        pc = site+2

    def bit(leaf, name, index):
        return ast.extract(index, index, words[leaf, name])

    if xgetbv is None:
        enabled = bit(1, "rdx", 26) & bit(1, "rcx", 9) & bit(1, "rcx", 19) & bit(7, "rbx", 29)
    elif xsave_flags == 3:
        site = xgetbv+2
        regions.append((xgetbv, xgetbv+13))
        run(machine, pc, site, regions, writes)
        if raw[site:site+3] != bytes.fromhex("0f01d0") or machine.get("ecx") != 0:
            raise ValueError("wrong XCR query")
        low = ast.variable(machine.cpu.newSymbolicVariable(32))
        high = ast.variable(machine.cpu.newSymbolicVariable(32))
        set_reg(machine, "rax", ast.zx(32, low))
        set_reg(machine, "rdx", ast.zx(32, high))
        enabled = bit(1, "rcx", 28) & bit(7, "rbx", 5) & ast.extract(1, 1, low) & ast.extract(2, 2, low)
        pc = site+3
    else:
        # XGETBV is outside the allowed regions on these three paths.
        enabled = ast.bv(0, 1)
    run(machine, pc, RETURN, regions, writes)
    flag = ast.zx(7, enabled)
    equal(machine, [machine.mem(cache), reg(machine, "al")], [flag, flag], "wrong backend flag")
    returned(machine, saved)


def cold_callers(raw, enabled):
    # Use the initializer contract, invalidating all SysV caller-saved registers
    # at return. Each caller has to recover its own live arguments.
    def call(machine, start, spec, regions, writes):
        entry, _, _, cache, _ = spec
        machine.put(cache, 1, 255)
        run(machine, start, entry, regions, writes)
        pc = machine.ret()
        machine.put(cache, 1, enabled)
        set_reg(machine, "rax", (reg(machine, "rax") & 0xffffffffffffff00) | enabled)
        return pc

    machine, saved = context(raw)
    machine.put(0x9b1e10, 8, CHACHA[0])
    machine.cpu.setConcreteMemoryAreaValue(0x98fd10, raw[0x98fd10:0x98fd20])
    machine.setreg("rdi", OUTPUT)
    machine.setreg("rsi", STATE)
    machine.setreg("rdx", STATE+32)
    key_nonce = [machine.arbitrary(STATE+i) for i in range(44)]
    regions = ((0x528d0, 0x5296c),)
    writes = ((STACK-0x80, STACK), (OUTPUT, OUTPUT+129))
    pc = call(machine, 0x528d0, CHACHA, regions, writes)
    run(machine, pc, RETURN, regions, writes)
    literal = lambda data: [machine.a.bv(byte, 8) for byte in data]
    machine.equal(OUTPUT, literal(b"expand 32-byte k")+key_nonce[:32]+literal(bytes(4))+
                  key_nonce[32:]+literal(bytes(65)), "cold stream initialization")
    returned(machine, saved)

    machine, _ = context(raw)
    machine.setreg("rdi", OUTPUT)
    key = machine.a.variable(machine.cpu.symbolizeRegister(machine.r.rsi))
    regions = ((0x56ee0, 0x56f1f), (0x56f96, 0x56fa9))
    writes = ((STACK-0x500, STACK),)
    pc = call(machine, 0x56ee0, POLY, regions, writes)
    run(machine, pc, 0x56fa9 if enabled else 0x56f1f, regions, writes)
    equal(machine, [reg(machine, "rsi"), reg(machine, "rbx")],
          [key, machine.a.bv(OUTPUT, 64)], "cold Poly1305 arguments")
    frame = ((STACK-48) & ~31)-1024
    if machine.get("rsp") != frame or machine.get("r15") != frame+0x1c4:
        raise ValueError("cold Poly1305 frame")

    machine, _ = context(raw)
    inputs = [machine.a.variable(machine.cpu.symbolizeRegister(getattr(machine.r, name)))
              for name in ("rdi", "rsi", "rdx")]
    regions = ((0x5d950, 0x5d986), (0x6050f, 0x60546))
    writes = ((STACK-0x190, STACK),)
    pc = call(machine, 0x5d950, SHA, regions, writes)
    if enabled:
        run(machine, pc, START, regions, writes)
        equal(machine, [reg(machine, name) for name in ("rdi", "rsi", "rdx")], inputs,
              "cold SHA compression arguments")
        if machine.get("rsp") != STACK:
            raise ValueError("cold SHA tail-call frame")
    else:
        run(machine, pc, 0x5d986, regions, writes)
        equal(machine, [machine.mem(machine.get("rsp")+0xf0, 8), reg(machine, "rsi"), reg(machine, "rdx")],
              inputs, "cold SHA fallback arguments")


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    evidence = json.loads((HERE/"image-evidence.json").read_bytes())
    if digest != evidence["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs = subprocess.check_output(["readelf", "-rW", service], text=True)
    if not re.search(r"^0*9b1e10\s+\w+\s+R_X86_64_RELATIVE\s+b710$", relocs, re.M):
        raise ValueError("wrong ChaCha20 initializer relocation")
    for spec in (CHACHA, POLY):
        for flags in range(4):
            initializer(raw, spec, flags)
    initializer(raw, SHA)
    for enabled in (0, 1):
        cold_callers(raw, enabled)
    rejected = []
    for spec, flags, offset, original, altered in (
        (CHACHA, 3, 0xb73e, 6, 2),
        (POLY, 3, 0xb7ac, 0x20, 0x10),
        (SHA, None, 0xb861, 0x02, 0x04),
    ):
        if raw[offset] != original:
            raise ValueError("unexpected mutation origin")
        changed = raw[:offset] + bytes([altered]) + raw[offset+1:]
        try:
            initializer(changed, spec, flags)
        except ValueError as error:
            if "wrong backend flag" not in str(error):
                raise
        else:
            raise ValueError("undetected feature mask mutation")
        rejected.append(hex(offset))
    caches = (CHACHA[3], POLY[3], 0x9b202a, SHA[3])
    with measured_image(raw, relocs, ()) as base:
        def flags():
            return [ctypes.c_ubyte.from_address(base+slot).value for slot in caches]
        if flags() != [255]*4:
            raise ValueError("replay requires a cold image")
        sessions = flights(base, READ, WRITE)
        if flags() != [1]*4:
            raise ValueError("native host did not select the checked implementations")
    sources = ("noise_cpu_features.py", "noise_handshake.py", "native_noise_flights.py",
               "snow_sha256.py", "sha256_blocks.py", "sha256_digest.py", "chacha_block.py", "chacha_bulk.py",
               "decrypt_decision.py", "entropy.py", "image-evidence.json", "x25519-provider-evidence.json")
    return {"service_sha256": digest, "native_sessions": sessions, "initial_cache_bytes": [255]*4,
            "final_cache_bytes": [1]*4, "rejected_changes": rejected, "inputs_sha256": {
                name: hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in sources}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    print(json.dumps(check(parser.parse_args().service), indent=2))
