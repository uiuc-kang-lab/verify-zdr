#!/usr/bin/env python3
"""Execute the linked Snow DH adapter and both caller gate instruction slices."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey

import check_integration as proof
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent


def hashed(label, index):
    return hashlib.sha256(label + bytes([index])).digest()


def vectors(runner, qemu, peer_aliases=False):
    alice = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
    bob = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
    alice_public = bytes.fromhex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")
    bob_public = bytes.fromhex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f")
    shared = bytes.fromhex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")
    reset_public = X25519PrivateKey.from_private_bytes(bytes(32)).public_key().public_bytes_raw()
    cases = []

    def snow(name, private, peer, expected):
        cases.append((name, bytes([0]) + private + peer, bytes([1]) + expected + bytes(32) + reset_public))

    snow("RFC 7748 Alice", alice, bob_public, shared)
    snow("RFC 7748 Bob", bob, alice_public, shared)
    for i in range(36):
        private = hashed(b"noise-dh-seed", i)
        if i < 4:
            peer = (i % 2).to_bytes(32, "little")
            expected = bytes(32)
        else:
            peer = hashed(b"noise-dh-peer", i)
            expected = X25519PrivateKey.from_private_bytes(private).exchange(X25519PublicKey.from_public_bytes(peer))
        snow(f"adapter {i}", private, peer, expected)

    alias_count = 0
    if peer_aliases:
        high = 1 << 255
        modulus = high - 19
        # The nineteen extra encodings before 2^255 each have a canonical
        # representative and a high-bit alias. The last canonical value is
        # a low-order input with only the high-bit alias.
        for private in (bytes(32), bytes([255]) * 32):
            key = X25519PrivateKey.from_private_bytes(private)
            for coordinate in (*range(19), modulus - 1):
                canonical = coordinate.to_bytes(32, "little")
                expected = (bytes(32) if coordinate in (0, 1, modulus - 1)
                            else key.exchange(X25519PublicKey.from_public_bytes(canonical)))
                residues = (coordinate, coordinate + modulus) if coordinate < 19 else (coordinate,)
                for residue in residues:
                    for bit in (0, high):
                        encoded = (residue | bit).to_bytes(32, "little")
                        snow(f"peer alias {alias_count}", private, encoded, expected)
                        alias_count += 1

    adapter_count = len(cases)
    values = [bytes(32)] + [(1 << bit).to_bytes(32, "little") for bit in range(256)]
    values += [hashlib.sha256(bytes([i])).digest() for i in range(32)]
    for op, name in [(1, "writer"), (2, "reader")]:
        for order, sequence in [("forward", values), ("reverse", reversed(values))]:
            for i, value in enumerate(sequence):
                cases.append((f"{name} {order} {i}", bytes([op]) + value + bytes(32), bytes([any(value)])))

    actual = subprocess.run([qemu, runner], input=b"".join(packet for _, packet, _ in cases),
                            capture_output=True, check=True, timeout=90).stdout
    pos = 0
    for label, _, expected in cases:
        if actual[pos:pos + len(expected)] != expected:
            raise ValueError(f"incorrect linked result for {label}")
        pos += len(expected)
    if len(actual) != pos:
        raise ValueError("unexpected trailing bytes from DH harness")
    return {"linked_snow_adapter": adapter_count, "rfc7748_published": 2, "low_order_peers": 4, "seeded_peers": 32,
            **({"canonical_and_aliased_peers": alias_count} if peer_aliases else {}),
            "distinct_gate_inputs": len(values), "writer_gate_executions": 2 * len(values),
            "reader_gate_executions": 2 * len(values)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--peer-aliases", action="store_true",
                        help="exercise every noncanonical field encoding with both high-bit values")
    args = parser.parse_args()
    layout = json.loads(proof.LAYOUT.read_text())
    layout.update(json.loads((HERE / "native-boundary-layout.json").read_text()))
    names = ["dh_adapter", "snow_dh", "snow_set", "mont_zeroize", "read_handshake", "write_handshake"]
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(args.elf, Path(directory), args.clang, args.lld,
                                     {name: layout[name] for name in names}, (HERE / "dh_vectors.S").read_text())
        print(json.dumps({"elf_sha256": proof.prepare_reset.RECORDED,
                          "cases": vectors(runner, args.qemu, args.peer_aliases)}, indent=2))


if __name__ == "__main__":
    main()
