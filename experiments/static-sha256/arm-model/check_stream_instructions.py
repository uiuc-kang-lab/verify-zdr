#!/usr/bin/env python3
"""Compare the supplemental stream instructions with Clang and QEMU AArch64."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import tempfile


ENCODINGS = (
    ("uzp1 v0.8b, v0.8b, v0.8b", 0x0E001800),
    ("uzp1 v0.8b, v5.8b, v4.8b", 0x0E0418A0),
    ("ldr s1, [x10], #4", 0xBC404541),
    ("ldr s1, [x11], #4", 0xBC404561),
    ("ldr s1, [x11], #-4", 0xBC5FC561),
)

PROGRAM = """
.text
.global _start
_start:
    sub sp, sp, #96
    mov x0, #0
    mov x1, sp
    mov x2, #32
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne fail
    ldp q5, q4, [sp]
    uzp1 v0.8b, v5.8b, v4.8b
    str q0, [sp, #32]
    mov v0.16b, v5.16b
    uzp1 v0.8b, v0.8b, v0.8b
    str q0, [sp, #48]
    mov x10, sp
    movi v1.16b, #255
    ldr s1, [x10], #4
    str q1, [sp, #64]
    add x11, sp, #4
    cmp x10, x11
    b.ne fail
    movi v1.16b, #255
    ldr s1, [x11], #-4
    str q1, [sp, #80]
    mov x12, sp
    cmp x11, x12
    b.ne fail
    mov x0, #1
    add x1, sp, #32
    mov x2, #64
    mov x8, #64
    svc #0
    cmp x0, #64
    b.ne fail
    mov x0, #0
    b done
fail:
    mov x0, #1
done:
    mov x8, #93
    svc #0
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    linker = [args.lld]
    if Path(args.lld).name == "rust-lld":
        linker += ["-flavor", "gnu"]
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        source, obj = work / "probe.s", work / "probe.o"
        assembler = [args.clang, "-target", "aarch64-linux", "-c", source, "-o", obj]
        source.write_text(".text\n" + "\n".join(asm for asm, _ in ENCODINGS) + "\n")
        subprocess.run(assembler, check=True)
        flat = work / "encoded"
        subprocess.run([*linker, "-m", "aarch64elf", "--oformat=binary", "--image-base=0",
                        "-Ttext=0", "-e", "0", obj, "-o", flat], check=True)
        if flat.read_bytes() != b"".join(struct.pack("<I", word) for _, word in ENCODINGS):
            raise ValueError("assembler instruction words differ from the stream model")

        source.write_text(PROGRAM)
        subprocess.run(assembler, check=True)
        exe = work / "probe"
        subprocess.run([*linker, "-m", "aarch64elf", "-static", "-e", "_start", obj, "-o", exe], check=True)
        rng = random.Random(8439)
        packets = [bytes(32), bytes([255]) * 32, bytes(range(32))]
        packets += [rng.randbytes(32) for _ in range(32)]
        for data in packets:
            left, right = data[:16], data[16:]
            expected = (left[:8:2] + right[:8:2] + bytes(8) + left[:8:2] * 2 + bytes(8)
                        + data[:4] + bytes(12) + data[4:8] + bytes(12))
            result = subprocess.run([args.qemu, exe], input=data, capture_output=True, check=True, timeout=10)
            if result.stdout != expected:
                raise ValueError(f"unexpected stream result for {data.hex()}")
    print(f"{len(ENCODINGS)} assembler encodings and {len(packets)} QEMU register/writeback cases passed")


if __name__ == "__main__":
    main()
