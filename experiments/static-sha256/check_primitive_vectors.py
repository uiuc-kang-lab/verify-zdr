#!/usr/bin/env python3
"""Exercise the complete linked X25519 and Noise cipher routines under qemu-aarch64."""
import argparse
import json
import random
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import check_integration as proof

HERE = Path(__file__).resolve().parent


def loads(data):
    phoff, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        kind, flags, off, addr, _, file_bytes, mem_bytes, _ = struct.unpack_from("<II6Q", data, phoff + size * i)
        if kind == 1:
            yield addr, flags, data[off:off + file_bytes], mem_bytes


def build_runner(artifact, directory, clang, lld, expected=proof.prepare_reset.RECORDED):
    layout = json.loads(proof.LAYOUT.read_text())
    layout.update(json.loads((HERE / "primitive-layout.json").read_text()))
    names = ("dalek_clamp", "aead_noise_encrypt", "aead_noise_decrypt")
    return build_linked_runner(artifact, directory, clang, lld, {name: layout[name] for name in names},
                               (HERE / "primitive_vectors.S").read_text(), expected)


def build_linked_runner(artifact, directory, clang, lld, entries, src, expected=proof.prepare_reset.RECORDED):
    data = proof.bind_code(artifact, directory, expected, entries)
    headers, sections = [], []
    for i, (addr, flags, blob, size) in enumerate(loads(data)):
        name = f"segment{i}"
        permissions = {4: "a", 5: "ax", 6: "aw"}[flags]
        (directory / name).write_bytes(blob)
        src += f'.section .{name},"{permissions}"\n.incbin "{name}"\n.space {size - len(blob)}\n'
        headers.append(f"{name} PT_LOAD FLAGS({flags});")
        sections.append(f".{name} {addr:#x} : {{ *(.{name}) }} :{name}")
    symbols = "\n".join(f"{name} = {entries[name]['pc']};" for name in entries)
    (directory / "main.S").write_text(src)
    (directory / "main.ld").write_text(
        "ENTRY(_start)\n" + symbols + "\nPHDRS {\n" + "\n".join(headers) + "\nrunner PT_LOAD FLAGS(5);\n}\n"
        "SECTIONS {\n" + "\n".join(sections) + "\n.runner 0xe00000 : { *(.text) } :runner\n}\n")
    subprocess.run([clang, "-target", "aarch64-linux", "-c", "main.S", "-o", "main.o"], cwd=directory, check=True)
    subprocess.run([lld, "-flavor", "gnu", "-m", "aarch64elf", "-T", "main.ld", "-o", "runner", "main.o"],
                   cwd=directory, check=True)
    runner = directory / "runner"
    loaded = {addr: (flags, blob, size) for addr, flags, blob, size in loads(runner.read_bytes())}
    for addr, flags, blob, size in loads(data):
        if loaded[addr] != (flags, blob.ljust(size, b"\0"), size):
            raise ValueError(f"candidate segment changed at {addr:#x}")
    return runner


def vectors(runner, qemu):
    counts = Counter()
    rng = random.Random(77488439)

    def check(op, key, msg, wanted, ad=b"", nonce=0, rejected=False):
        if len(key) != 32 or len(ad) + len(msg) > 1500 or (op == 2 and len(msg) < 16):
            raise ValueError("vector exceeds harness bounds")
        header = struct.pack("<IIQII8x", op, 0, nonce, len(ad), len(msg))
        packet = (header + key + ad + msg).ljust(2048, b"\0")
        run = subprocess.run([qemu, runner], input=packet, capture_output=True, timeout=20)
        if (run.returncode, run.stdout) != (2 if rejected else 0, wanted):
            raise ValueError(f"vector {op} failed at AD {len(ad)}, input {len(msg)}, nonce {nonce}: {run.stderr!r}")
        counts["reject" if rejected else ("x25519", "encrypt", "decrypt")[op]] += 1

    # RFC 7748 section 6.1 and its two representations of the high peer bit.
    alice = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
    bob = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
    apub = bytes.fromhex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")
    bpub = bytes.fromhex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f")
    shared = bytes.fromhex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")
    base = (9).to_bytes(32, "little")
    for key, peer, secret in ((alice, base, apub), (bob, base, bpub), (alice, bpub, shared), (bob, apub, shared)):
        check(0, key, peer, secret)
        check(0, key, peer[:-1] + bytes([peer[-1] ^ 128]), secret)
    prime = 2**255 - 19
    for u in (0, 1, prime - 1, prime, prime + 1):
        check(0, alice, u.to_bytes(32, "little"), bytes(32))
    for _ in range(48):
        key, peer = rng.randbytes(32), rng.randbytes(32)
        result = X25519PrivateKey.from_private_bytes(key).exchange(X25519PublicKey.from_public_bytes(peer))
        check(0, key, peer, result)

    def cipher(key, nonce, ad, msg, expected_tag=None):
        ct = ChaCha20Poly1305(key).encrypt(b"\0" * 4 + nonce.to_bytes(8, "little"), msg, ad)
        if expected_tag is not None and ct[-16:] != expected_tag:
            raise ValueError("RFC 8439 reference vector mismatch")
        check(1, key, msg, ct, ad, nonce)
        check(2, key, ct, msg, ad, nonce)
        changed = bytearray(ct)
        changed[-1] ^= 1
        check(2, key, changed, ct[:-16], ad, nonce, rejected=True)
        check(2, key, ct, ct[:-16], ad + b"\x00", nonce, rejected=True)
        check(2, key, ct, ct[:-16], ad, nonce ^ 1, rejected=True)
        if msg:
            changed = bytearray(ct)
            changed[0] ^= 1
            check(2, key, changed, changed[:-16], ad, nonce, rejected=True)

    # RFC 8439 Appendix A.5 uses a nonce representable by the Noise u64 interface.
    msg = ("Internet-Drafts are draft documents valid for a maximum of six months and may be updated, replaced, "
           "or obsoleted by other documents at any time. It is inappropriate to use Internet-Drafts as reference "
           "material or to cite them other than as /“work in progress./”").encode()
    cipher(bytes.fromhex("1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0"),
           0x0807060504030201, bytes.fromhex("f33388860000000000004e91"), msg,
           bytes.fromhex("eead9d67890cbb22392336fea1851f38"))
    lengths = (0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 127, 128, 129, 255, 256, 257, 513)
    for i, length in enumerate(lengths):
        for adlen in (0, lengths[-i-1], 16):
            nonce = (0, 2**64 - 1, rng.getrandbits(64))[i % 3]
            cipher(rng.randbytes(32), nonce, rng.randbytes(adlen), rng.randbytes(length))
    # Snow binds the handshake transcript as AD and authenticates an empty payload.
    for _ in range(6):
        key, ad = rng.randbytes(32), rng.randbytes(32)
        tag = ChaCha20Poly1305(key).encrypt(bytes(12), b"", ad)
        check(1, key, b"", tag, ad)
        check(2, key, tag, b"", ad)
        for index in range(16):
            altered = bytearray(tag)
            altered[index] ^= 1
            check(2, key, altered, b"", ad, rejected=True)
        changed_ad = bytes([ad[0] ^ 1]) + ad[1:]
        check(2, key, tag, b"", changed_ad, rejected=True)
        check(2, key, tag, b"", ad, 1, rejected=True)
    return dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--sha256", default=proof.prepare_reset.RECORDED, help="required linked ELF digest")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        runner = build_runner(args.elf, Path(directory), args.clang, args.lld, args.sha256)
        print(json.dumps(dict(elf_sha256=args.sha256,
                              cases=vectors(runner, args.qemu)), indent=2))


if __name__ == "__main__":
    main()
