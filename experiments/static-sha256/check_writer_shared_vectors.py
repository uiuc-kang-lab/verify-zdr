#!/usr/bin/env python3
"""Check the linked writer, its HKDF intermediates, and the 48-byte record at return."""
import argparse
import hashlib
import hmac
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import check_integration as proof
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
WRITER = 0xb06eb8


def replace_instruction(image, address, expected, instruction):
    phoff, = struct.unpack_from("<Q", image, 32)
    stride, count = struct.unpack_from("<HH", image, 54)
    for index in range(count):
        kind, flags, off, va, _, size, _, _ = struct.unpack_from("<II6Q", image, phoff + index * stride)
        if kind == 1 and flags == 5 and address % 4 == 0 and va <= address <= va + size - 4:
            offset = off + address - va
            if struct.unpack_from("<I", image, offset)[0] != expected:
                raise ValueError(f"unexpected linked instruction at {address:#x}")
            struct.pack_into("<I", image, offset, instruction)
            return
    raise ValueError(f"missing executable instruction at {address:#x}")


def runners(runner):
    original = runner.read_bytes()
    image = bytearray(original)
    entry, = struct.unpack_from("<Q", image, 24)
    observe = entry + 4
    # Instrument the destinations after the candidate's conditional branch.
    for offset, outcome, first, second in ((1036, 0, 0x2a1f03e0, 0x390103ff),
                                          (204, 1, 0xd10143a0, 0x910103e3)):
        pc = WRITER + offset
        displacement = observe - (pc + 4)
        if displacement % 4 or not -(1 << 27) <= displacement < (1 << 27):
            raise ValueError("observation branch out of range")
        replace_instruction(image, pc, first, 0x5280000b | outcome << 5)
        replace_instruction(image, pc + 4, second, 0x14000000 | ((displacement // 4) & 0x3ffffff))

    programs = {}
    for label, mutation in (("observed", None), ("reversed", (WRITER + 200, 0x54001a20, 0x54001a21)),
                            ("wrong_peer", (WRITER + 104, 0xaa1603e2, 0xaa1703e2)),
                            ("retained_private", (0xb0ea80 + 160, 0xd63f02e0, 0xd503201f))):
        program = image.copy()
        if mutation is not None:
            replace_instruction(program, *mutation)
        path = runner.with_name(label)
        path.write_bytes(program)
        path.chmod(0o700)
        programs[label] = path
    # The observation table starts at the ELF runner's entry. Each branch
    # runs only after the candidate reaches its named native instruction.
    def observe_at(program, pc, expected, table_offset):
        displacement = entry + table_offset - pc
        if displacement % 4 or not -(1 << 27) <= displacement < (1 << 27):
            raise ValueError("HKDF observation branch out of range")
        replace_instruction(program, pc, expected, 0x14000000 | ((displacement // 4) & 0x3ffffff))

    for label in ("hkdf_input", "hkdf_outputs", "changed_counter"):
        program = bytearray(original)
        observe_at(program, WRITER + 1036, 0x2a1f03e0, 16)
        if label == "hkdf_input":
            observe_at(program, 0xb0740c, 0xd10303ff, 8)
        else:
            observe_at(program, WRITER + 308, 0xd10243a0, 12)
        if label == "changed_counter":
            replace_instruction(program, WRITER + 264, 0x52800048, 0x52800068)
        path = runner.with_name(label)
        path.write_bytes(program)
        path.chmod(0o700)
        programs[label] = path
    programs["full_record"] = runner
    altered = bytearray(original)
    replace_instruction(altered, WRITER + 264, 0x52800048, 0x52800068)
    path = runner.with_name("full_changed_counter")
    path.write_bytes(altered)
    path.chmod(0o700)
    programs["full_changed_counter"] = path
    return programs


def public_key(raw):
    basepoint = X25519PublicKey.from_public_bytes((9).to_bytes(32, "little"))
    return X25519PrivateKey.from_private_bytes(raw).exchange(basepoint)


def contribution(key, peer):
    try:
        return X25519PrivateKey.from_private_bytes(key).exchange(X25519PublicKey.from_public_bytes(peer))
    except ValueError:
        # The reference backend signals a low-order input by rejecting its all-zero shared value.
        return bytes(32)


def vectors(programs, qemu):
    rng = random.Random(1036204)
    peers = [n.to_bytes(32, "little") for n in
             (0, 1, 2**255-20, 2**255-19, 2**255-18, 2**255, 2**255+1, 9, 2**255+9)]
    peers.extend(rng.randbytes(32) for _ in range(15))
    retired = bytes(32) + public_key(bytes(32))
    zero = 0
    for peer in peers:
        private, prior, ck = rng.randbytes(32), rng.randbytes(32), rng.randbytes(32)
        public = public_key(private)
        shared = contribution(private, peer)
        zero += int(not any(shared))
        for variant, elf in programs.items():
            packet = private + prior + peer + ck
            if variant in ("full_record", "full_changed_counter"):
                if any(shared):
                    prk = hmac.digest(ck, shared, "sha256")
                    first = hmac.digest(prk, bytes([1]), "sha256")
                    counter = 3 if variant == "full_changed_counter" else 2
                    second = hmac.digest(prk, first + bytes([counter]), "sha256")
                    transcript = hashlib.sha256(prior + public).digest()
                    tag = ChaCha20Poly1305(second).encrypt(bytes(12), b"", transcript)
                    final_hash = hashlib.sha256(transcript + tag).digest()
                    expected = bytes([1]) + public + tag + first + final_hash + bytes(32) + retired
                else:
                    expected = bytes(1) + bytes([0xa5])*48 + ck + prior + bytes([0xcf])*32 + retired
            elif variant in ("hkdf_input", "hkdf_outputs", "changed_counter"):
                expected = b""
                if any(shared):
                    if variant == "hkdf_input":
                        expected = ck + shared
                    else:
                        prk = hmac.digest(ck, shared, "sha256")
                        first = hmac.digest(prk, bytes([1]), "sha256")
                        counter = 3 if variant == "changed_counter" else 2
                        second = hmac.digest(prk, first + bytes([counter]), "sha256")
                        expected = prk + first + second + hashlib.sha256(prior + public).digest()
            else:
                value = contribution(private, private) if variant == "wrong_peer" else shared
                accepted = bool(any(value)) != (variant == "reversed")
                clamped = bytes([private[0] & 248]) + private[1:31] + bytes([(private[-1] & 63) | 64])
                obj = clamped + public if variant == "retained_private" else retired
                expected = public + hashlib.sha256(prior + public).digest() + value + bytes([1]) + value + bytes([accepted]) + obj
            run = subprocess.run([qemu, elf], input=packet, capture_output=True, timeout=20)
            if run.returncode or run.stdout != expected:
                raise ValueError(f"{variant} produced the wrong writer state for peer {peer.hex()}")
    if not 0 < zero < len(peers):
        raise ValueError("writer corpus did not exercise both gate outcomes")
    return {"writer_executions": len(peers), "zero": zero, "nonzero": len(peers)-zero,
            "mutation_executions": 3*len(peers), "extract_calls": len(peers)-zero,
            "three_hmac_derivations": len(peers)-zero, "changed_counter_derivations": len(peers)-zero,
            "zero_peers_filtered_before_hkdf": zero, "complete_writer_returns": len(peers),
            "complete_changed_counter_returns": len(peers)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    layout = json.loads(proof.LAYOUT.read_text())
    layout.update(json.loads((HERE / "native-boundary-layout.json").read_text()))
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(args.elf, Path(directory), args.clang, args.lld,
                                     {"write_handshake": layout["write_handshake"]}, (HERE / "writer_shared_vectors.S").read_text())
        print(json.dumps({"elf_sha256": proof.prepare_reset.RECORDED, "cases": vectors(runners(runner), args.qemu)}, indent=2))


if __name__ == "__main__":
    main()
