#!/usr/bin/env python3
"""Compare opcodes to Clang and observable register values to QEMU AArch64."""

import argparse
from pathlib import Path
import random
import struct
import subprocess
import tempfile


# The candidate's X25519, ChaCha and DH slots, plus boundary registers/lane.
ENCODINGS = (
    ("bsl v0.16b, v5.16b, v4.16b", 0x6E641CA0),
    ("fmov s0, w7", 0x1E2700E0),
    ("fmov s1, w6", 0x1E2700C1),
    ("fmov s0, w1", 0x1E270020),
    ("fmov s1, w14", 0x1E2701C1),
    ("fmov s2, w14", 0x1E2701C2),
    ("fmov s3, w12", 0x1E270183),
    ("fmov w0, s1", 0x1E260020),
    ("blr x8", 0xD63F0100),
    ("blr x23", 0xD63F02E0),
    ("blr x30", 0xD63F03C0),
    ("blr xzr", 0xD63F03E0),
    ("cmeq v2.16b, v1.16b, #0", 0x4E209822),
    ("cmeq v3.16b, v0.16b, #0", 0x4E209803),
    ("addp v2.16b, v2.16b, v2.16b", 0x4E22BC42),
    ("addp v3.16b, v3.16b, v3.16b", 0x4E23BC63),
    ("umov w8, v2.h[0]", 0x0E023C48),
    ("umov w9, v3.h[0]", 0x0E023C69),
    ("umov w9, v5.h[7]", 0x0E1E3CA9),
)


def check_encodings(clang, linker, work):
    assembly = work / "encodings.s"
    assembly.write_text(".text\n" + "\n".join(ins for ins, _ in ENCODINGS) + "\n")
    obj = work / "encodings.o"
    binary = work / "encodings.bin"
    subprocess.run([clang, "-target", "aarch64-linux", "-c", assembly, "-o", obj], check=True)
    subprocess.run([*linker, "-m", "aarch64elf", "--oformat=binary", "--image-base=0", "-Ttext=0",
                    "-e", "0", obj, "-o", binary], check=True)
    words = [word for word, in struct.iter_unpack("<I", binary.read_bytes())]
    if words != [expected for _, expected in ENCODINGS]:
        raise ValueError(f"unexpected instruction words {words!r}")


def reference(mask, left, right, general):
    selected = bytes((a & m) | (b & ~m) for m, a, b in zip(mask, left, right))
    scalar = (general & 0xFFFFFFFF).to_bytes(16, "little")
    equal_zero = bytes(255 if a == 0 else 0 for a in left)
    pair_sums = bytes((v[i] + v[i + 1]) % 256 for v in (left, right) for i in range(0, 16, 2))
    lane = left[14:16] + bytes(6)
    return selected + scalar + equal_zero + pair_sums + lane


def check_runtime(clang, linker, qemu, work):
    assembly = Path(__file__).with_name("instruction_probe.S")
    obj = work / "probe.o"
    exe = work / "probe"
    subprocess.run([clang, "-target", "aarch64-linux", "-c", assembly, "-o", obj], check=True)
    subprocess.run([*linker, "-m", "aarch64elf", "-static", "-e", "_start", obj, "-o", exe],
                   check=True)
    zeros = bytes(16)
    ones = bytes([255]) * 16
    ramp = bytes(range(16))
    vectors = [
        (zeros, zeros, ones, 0),
        (ones, ones, zeros, 2**64 - 1),
        (bytes([0x55, 0xAA]) * 8, ramp, ramp[::-1], 0xABCD123480000001),
    ]
    rng = random.Random(7748)
    for _ in range(32):
        vectors.append((rng.randbytes(16), rng.randbytes(16), rng.randbytes(16), rng.getrandbits(64)))
    for i, (mask, left, right, general) in enumerate(vectors):
        inputs = mask + left + right + general.to_bytes(8, "little")
        result = subprocess.run([qemu, exe], input=inputs, capture_output=True, check=True)
        if result.stdout != reference(mask, left, right, general):
            raise ValueError(f"unexpected register values for vector {i}")
    return len(vectors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    linker = [args.lld]
    if Path(args.lld).name == "rust-lld":
        linker.extend(["-flavor", "gnu"])
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        check_encodings(args.clang, linker, work)
        count = check_runtime(args.clang, linker, args.qemu, work)
    print(f"{len(ENCODINGS)} opcode matches, {count} QEMU register and branch checks passed")


if __name__ == "__main__":
    main()
