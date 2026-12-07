#!/usr/bin/env python3
"""Compare the finite sign quotient with the service's linked Snow public-key path."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey

HERE = Path(__file__).resolve().parent
STATIC = HERE.parents[1] / 'experiments/static-sha256'
sys.path.insert(0, str(STATIC))
from check_primitive_vectors import build_linked_runner
from check_integration import prepare_reset

ALPHABET = 2**251
OFFSET = 27742317777372353535851937790883648493
FRAMED = json.loads((STATIC / 'framing-profile-evidence.json').read_text())['candidate_linked_sha256']


def indices():
    low = {0, 1, 2, OFFSET//2, OFFSET-1, OFFSET}
    for i in range(16):
        seed = hashlib.sha256(f'fixed-base-quotient-{i}'.encode()).digest()
        low.add(int.from_bytes(seed, 'little') % (OFFSET+1))
    return sorted(low | {OFFSET-i for i in low} |
                  {OFFSET+1, OFFSET+2, ALPHABET//2, ALPHABET-2, ALPHABET-1})


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in (prepare_reset.RECORDED, FRAMED):
        raise ValueError('Unrecognized ARM64 service image')
    layout = json.loads((STATIC/'edwards-layout.json').read_text())
    layout['snow_set'] = json.loads((STATIC/'native-boundary-layout.json').read_text())['snow_set']
    positions = indices()
    seeds = [(8*(ALPHABET+i)).to_bytes(32,'little') for i in positions]
    packets = b''.join(bytes(1) + seed + bytes(128) for seed in seeds)
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(elf, Path(directory), clang, lld, layout,
                                     (STATIC/'edwards_vectors.S').read_text(), expected=digest)
        native = subprocess.run([qemu, runner], input=packets, capture_output=True,
                                check=True, timeout=180).stdout
    if len(native) != 128 * len(seeds):
        raise ValueError('Missing or extra Snow output')
    base = X25519PublicKey.from_public_bytes((9).to_bytes(32,'little'))
    reset = bytes(32) + X25519PrivateKey.from_private_bytes(bytes(32)).exchange(base)
    results = {}
    for k, (i, seed) in enumerate(zip(positions, seeds)):
        returned = native[128*k:128*(k+1)]
        public = returned[32:64]
        expected_public = X25519PrivateKey.from_private_bytes(seed).exchange(base)
        if returned[:32] != seed or returned[64:] != reset or public != expected_public:
            raise ValueError(f'Incorrect public key, saved private bytes or reset at index {i}')
        results[i] = public
    counts = {'same_index':0, 'reflected':0, 'distinct':0}
    for i in positions:
        for j in positions:
            same = i == j
            reflected = i+j == OFFSET
            if (results[i] == results[j]) != (same or reflected):
                raise ValueError(f'Native sign quotient mismatch at {(i,j)}')
            if same:
                counts['same_index'] += 1
            elif reflected:
                counts['reflected'] += 1
            else:
                counts['distinct'] += 1
    return {
        'elf_sha256': digest,
        'indices': len(positions),
        'ordered_comparisons': counts,
        'setter_calls_including_reset': 2 * len(positions),
        'native_outputs_sha256': hashlib.sha256(native).hexdigest(),
    }


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf',type=Path)
    p.add_argument('--clang',default='clang')
    p.add_argument('--lld',default='ld.lld')
    p.add_argument('--qemu',default='qemu-aarch64')
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
