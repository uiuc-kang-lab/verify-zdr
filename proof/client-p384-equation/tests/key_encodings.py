#!/usr/bin/env python3
"""Replay the five archived signatures with both SEC 1 signer-key encodings."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ec

VECTORS = Path(__file__).resolve().parents[2] / 'client-p384'
sys.path.insert(0, str(VECTORS))
from vectors import CLIENT, build_linked_runner, historical_signatures, selected


def check(elf, clang, lld, qemu):
    _, names, images = selected(elf)
    layout = {}
    for entry, symbol in (('verify_sig', 'nitro'), ('libc_start', '__libc_start_main')):
        pc, code = images[symbol]
        layout[entry] = dict(symbol=names[symbol], pc=hex(pc), bytes=len(code), sha256=hashlib.sha256(code).hexdigest())

    # The archive iterator also contains the root's self-signature. The original
    # client starts its path at the trust anchor and verifies the remaining five.
    signatures = list(historical_signatures())[1:]
    if len(signatures) != 5:
        raise ValueError('unexpected historical signing inputs')
    fixture = (VECTORS / 'fixture.S').read_text()
    width_argument = '    mov x2, #97\n'
    if fixture.count(width_argument) != 1:
        raise ValueError('the existing signature adapter changed its key-length argument')

    for width, form in ((49, serialization.PublicFormat.CompressedPoint),
                        (97, serialization.PublicFormat.UncompressedPoint)):
        # Keep the fixed digest and signature offsets in the driver. Only the
        # prefix described by the real Rust slice is part of the public key.
        driver = fixture.replace(width_argument, f'    mov x2, #{width}\n')
        with tempfile.TemporaryDirectory() as tmp:
            runner = build_linked_runner(elf, Path(tmp), clang, lld, layout, driver, CLIENT)
            for public, digest, signature in signatures:
                key = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP384R1(), public)
                encoded = key.public_bytes(serialization.Encoding.X962, form)
                if len(encoded) != width:
                    raise ValueError('unexpected encoded point width')
                slot = encoded.ljust(97, b'\0')
                changed = bytes([digest[0] ^ 1]) + digest[1:]
                for cpu in ('max', 'cortex-a53'):
                    for message, expected in ((digest, 1), (changed, 0)):
                        result = subprocess.run([qemu, '-cpu', cpu, str(runner)], input=slot + message + signature,
                                                capture_output=True, timeout=30)
                        if result.returncode != expected or result.stdout or result.stderr:
                            raise ValueError(f'{cpu}, {width}-byte key, expected status {expected}: {result}')
    print('Each CPU accepted all five signatures with both key encodings and rejected each changed digest.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    parser.add_argument('--clang', default='clang')
    parser.add_argument('--lld', default='ld.lld')
    parser.add_argument('--qemu', default='qemu-aarch64')
    args = parser.parse_args()
    check(args.elf, args.clang, args.lld, args.qemu)
