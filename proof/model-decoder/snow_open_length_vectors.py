"""Compare all payload remainders across the public Noise opening ABI on both CPU profiles."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from snow_open32_vectors import IMAGES, PRIM, build_linked_runner, check_registers, data, require


def corpus():
    commands, results = bytearray(), bytearray()
    lengths = [*range(1, 129), 191, 192, 193, 255, 256, 257, 1024, 16383, 16384, 16401, 65519]
    zeros = set()
    for n in lengths:
        salt = struct.pack("<I", n)
        key = data(b"key" + salt, 32)
        nonce = int.from_bytes(data(b"sequence" + salt, 8), "little")
        plain = data(b"text" + salt, n)
        ad = data(b"aad" + salt, (0, 1, 15, 16, 17, 32, 33, 65)[n % 8])
        wire = ChaCha20Poly1305(key).encrypt(bytes(4) + struct.pack("<Q", nonce), plain, ad)
        capacity = n + (n % 4)
        for ok in (True, False):
            record = bytearray(wire)
            if not ok:
                record[n + n % 16] ^= 1
            header = b"\0" + b"\xff" * 7 + struct.pack("<Q", n) if ok else b"\1\6" + b"\xff" * 14
            commands += key + struct.pack("<4Q", nonce, len(ad), n, capacity) + ad + record
            results += header + b"\xa5" + (plain if ok else record[:n]) + b"\xa5" * (capacity - n + 1) + record
        zeros.add(n % 64)
    return bytes(commands) + bytes(64), bytes(results), lengths, sorted(zeros)


def run(elf, clang, lld, qemu):
    image = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(image in IMAGES, "unknown service ELF")
    commands, expected, lengths, remainders = corpus()
    layout = json.loads((PRIM / "primitive-layout.json").read_bytes())
    profiles = {}
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(elf, Path(tmp), clang, lld, {"snow_open": layout["aead_noise_decrypt"]},
                                     check_registers(), image)
        for cpu in ("max", "cortex-a53"):
            output = subprocess.run([qemu, "-cpu", cpu, runner], input=commands,
                                    check=True, capture_output=True, timeout=180).stdout
            require(output == expected, "public bytes, result or preserved bank differs on " + cpu)
            profiles[cpu] = hashlib.sha256(output).hexdigest()
    return {"elf_sha256": image, "profiles": profiles, "accepted_per_profile": len(lengths),
            "rejected_per_profile": len(lengths), "minimum": min(lengths), "maximum": max(lengths),
            "payload_remainders": remainders, "corpus_sha256": hashlib.sha256(commands).hexdigest()}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for flag, value in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + flag, default=value)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
