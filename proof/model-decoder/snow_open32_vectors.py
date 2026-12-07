"""Exercise accepted records, tag rejection, and the public preserved register bank."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from snow_open_vectors import IMAGES, PRIM, build_linked_runner, data, require


def check_registers():
    # Keep the fixture's live length and I/O registers. Give otherwise unused
    # nonvolatile registers distinct nonzero values and check every X19..X29.
    lines = [f"mov x{reg},#{0x7051 + reg}" for reg in range(25, 30)]
    for reg in range(19, 30):
        lines.append(f"str x{reg},[sp,#{128 + 8 * (reg - 19)}]")
    lines.extend(["mov x9,sp", "str x9,[sp,#216]", "bl snow_open"])
    for reg in range(19, 30):
        lines += [f"ldr x9,[sp,#{128 + 8 * (reg - 19)}]", f"cmp x9,x{reg}", "b.ne failure"]
    lines += ["ldr x9,[sp,#216]", "mov x10,sp", "cmp x9,x10", "b.ne failure"]
    fixture = (PRIM / "snow_open_vectors.S").read_text()
    call = "    bl snow_open\n"
    require(fixture.count(call) == 1, "fixture call changed")
    return fixture.replace(call, "\n".join("    " + line for line in lines) + "\n")


def corpus():
    commands, outputs, cases = bytearray(), bytearray(), {}
    for index, length in enumerate((0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255)):
        prefix = struct.pack("<I", index)
        key = data(b"open32 key" + prefix, 32)
        nonce = (0, 1, 2**64 - 1, 2**63)[index % 4]
        ad, plain = data(b"open32 ad" + prefix, length), data(b"open32 payload" + prefix, 32)
        correct = ChaCha20Poly1305(key).encrypt(bytes(4) + struct.pack("<Q", nonce), plain, ad)
        for mode in ("match", "alter_first_cipher_byte", "alter_last_cipher_byte", "alter_tag", "alter_nonce", "alter_aad"):
            wire, supplied_ad, supplied_nonce = bytearray(correct), ad, nonce
            if mode == "alter_first_cipher_byte":
                wire[0] ^= 128
            if mode == "alter_last_cipher_byte":
                wire[31] ^= 1
            if mode == "alter_tag":
                wire[32 + index % 16] ^= 8
            if mode == "alter_nonce":
                supplied_nonce ^= 2**63
            if mode == "alter_aad":
                supplied_ad += b"\x9e"
            capacity = 32 + index % 4
            commands += key + struct.pack("<4Q", supplied_nonce, len(supplied_ad), 32, capacity) + supplied_ad + wire
            record = b"\0" + b"\xff" * 7 + struct.pack("<Q", 32) if mode == "match" else b"\1\6" + b"\xff" * 14
            outputs += record + b"\xa5" + (plain if mode == "match" else wire[:32]) + b"\xa5" * (capacity - 31) + wire
            cases[mode] = cases.get(mode, 0) + 1
    return bytes(commands) + bytes(64), bytes(outputs), cases


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service image")
    wire, expected, cases = corpus()
    layout = json.loads((PRIM / "primitive-layout.json").read_bytes())
    profiles = {}
    with tempfile.TemporaryDirectory() as tmp:
        program = build_linked_runner(elf, Path(tmp), clang, lld, {"snow_open": layout["aead_noise_decrypt"]},
                                      check_registers(), digest)
        for cpu in ("max", "cortex-a53"):
            actual = subprocess.run([qemu, "-cpu", cpu, program], input=wire, capture_output=True, check=True, timeout=60)
            require(actual.stdout == expected, "public return differs on " + cpu)
            profiles[cpu] = hashlib.sha256(actual.stdout).hexdigest()
    return {"elf_sha256": digest, "cases": cases, "profiles": profiles,
            "corpus_sha256": hashlib.sha256(wire).hexdigest(), "checked_registers": ["SP", *[f"X{i}" for i in range(19, 30)]]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for flag, default in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + flag, default=default)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
