#!/usr/bin/env python3
"""Compare the pinned ARM64 client's two SHA-512 paths and its SHA-384 provider against reference results."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

spec = importlib.util.spec_from_file_location("client_sha384_profile", Path(__file__).with_name("check.py"))
proof = importlib.util.module_from_spec(spec)
spec.loader.exec_module(proof)
from check_primitive_vectors import build_linked_runner

MASK = (1 << 64) - 1


def rotate(x, bits):
    return (x >> bits) | ((x << (64 - bits)) & MASK)


def compression(state, block, constants):
    words = list(struct.unpack(">16Q", block))
    for t in range(16, 80):
        x, y = words[t - 15], words[t - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((s1 + words[t - 7] + s0 + words[t - 16]) & MASK)
    a, b, c, d, e, f, g, h = state
    for k, w in zip(constants, words):
        s1 = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        s0 = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        t1 = h + s1 + ((e & f) ^ (~e & g)) + k + w
        t2 = s0 + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return tuple((x + y) & MASK for x, y in zip(state, (a, b, c, d, e, f, g, h)))


def check_vectors(runner, qemu):
    def run(packet, wanted):
        completed = subprocess.run([qemu, "-cpu", "max", runner], input=packet,
                                   capture_output=True, timeout=20)
        if completed.returncode or completed.stdout != wanted:
            raise ValueError(f"ARM64 vector failed for input {hashlib.sha256(packet).hexdigest()}"
                             f" with status {completed.returncode} and stderr {completed.stderr!r}")

    constants = struct.unpack("<80Q", proof.fips_round_constants())
    lengths = (0, 1, 3, 15, 47, 48, 63, 64, 111, 112, 113, 127, 128, 129,
               239, 240, 255, 256, 257, 511, 512, 513, 1024, 1535)
    results = {}
    for path, capability in (("scalar", 0), ("armv8_sha512", 64)):
        random_bytes = random.Random(384).randbytes
        digest_count = 0
        for length in lengths:
            message = b"abc" if length == 3 else random_bytes(length)
            for split in sorted({0, length // 2, length, *(min(length, n) for n in (111, 112, 127, 128))}):
                header = struct.pack("<4I", 0, length, split, capability)
                run(header + message, hashlib.sha384(message).digest())
                digest_count += 1
        blocks = [(bytes([b]) * 64, bytes([b]) * 128) for b in (0, 0xff, 0x55, 0xaa)]
        for count in (1, 2, 3, 8):
            blocks.extend((random_bytes(64), random_bytes(128 * count)) for _ in range(32))
        for initial, data in blocks:
            state = struct.unpack("<8Q", initial)
            for offset in range(0, len(data), 128):
                state = compression(state, data[offset:offset + 128], constants)
            run(struct.pack("<II", 1, capability) + initial + data, struct.pack("<8Q", *state))
        edge_counts = {0: (0, 0), 111: (MASK, 0), 112: (0, MASK), 127: (MASK, MASK)}
        for used in range(128):
            initial = struct.unpack("<8Q", random_bytes(64))
            lo, hi = struct.unpack("<2Q", random_bytes(16))
            lo, hi = edge_counts.get(used, (lo, hi))
            buffer = random_bytes(128)
            context = struct.pack("<10Q128s2I", *initial, lo, hi, buffer, used, 48)
            padded = buffer[:used] + b"\x80" + bytes((-used - 17) % 128) + struct.pack(">2Q", hi, lo)
            state = initial
            for offset in range(0, len(padded), 128):
                state = compression(state, padded[offset:offset + 128], constants)
            run(struct.pack("<II", 2, capability) + context, struct.pack(">6Q", *state[:6]))
        results[path] = dict(provider_digests=digest_count, arbitrary_state_compressions=len(blocks),
                             buffered_finalizers=128)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        layout = json.loads(proof.LAYOUT.read_text())
        proof.bind(args.elf, work, proof.CLIENT, layout)
        runner = build_linked_runner(args.elf, work, args.clang, args.lld,
                                     {"dispatcher": layout["dispatcher"], "sha384_final": layout["final"]},
                                     (proof.HERE / "vectors.S").read_text(), proof.CLIENT)
        print(json.dumps(dict(elf_sha256=proof.CLIENT, cases=check_vectors(runner, args.qemu)), indent=2))


if __name__ == "__main__":
    main()
