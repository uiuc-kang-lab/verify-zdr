#!/usr/bin/env python3
"""Exercise the linked BF16 constructor and inspect its result, cache and guards."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'experiments/static-sha256'))
from check_primitive_vectors import build_linked_runner
from check_integration import prepare_reset

IMAGES = {
    prepare_reset.RECORDED,
    'd6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded',
}
WEIGHT_BYTES = 1_192_099_840
CACHE_WORDS = 57_344
ACTIVATION_BYTES = 69_632
MAX_WORD = 2**64 - 1


def cases():
    for size in (0, 1, WEIGHT_BYTES - 1, WEIGHT_BYTES + 1, 2**32 + WEIGHT_BYTES, MAX_WORD):
        for cap in (0, 1, 2049):
            yield size, cap, 0
    for cap in (0, 2049, 2**32+1, MAX_WORD):
        yield WEIGHT_BYTES, cap, 0
    for cap in (1, 2, 3, 31, 2047, 2048):
        for cells in (CACHE_WORDS*cap - 1, CACHE_WORDS*cap, CACHE_WORDS*cap + 1):
            yield WEIGHT_BYTES, cap, cells


def check_output(payload, size, cap, cells):
    if len(payload) != 69_992:
        raise ValueError('missing guarded result record')
    model, cache, before, first, middle, last, after = struct.unpack_from('<7Q', payload)
    if before != MAX_WORD or after != MAX_WORD:
        raise ValueError('cache boundary changed')
    guarded = bytearray(b'\xa5' * (len(payload)-56))
    tag = 0 if size != WEIGHT_BYTES else 2 if not 1 <= cap <= 2048 else 1 if cells != CACHE_WORDS*cap else None
    start = 8
    if tag is None:
        struct.pack_into('<11Q', guarded, start,
                         2, model, WEIGHT_BYTES, 28, cap, 0, 0, 2048, cache, cells, 0)
        guarded[start + 88] = 1
        struct.pack_into('<Q', guarded, start + 96, cap)
        guarded[start+104:start+104+ACTIVATION_BYTES] = bytes(ACTIVATION_BYTES)
        expected_sample = 0
    else:
        struct.pack_into('<QB', guarded, start, MAX_WORD, tag)
        expected_sample = MAX_WORD
    if (first, middle, last) != (expected_sample,) * 3 or payload[56:] != guarded:
        raise ValueError(f'wrong result, adjacent bytes or cache samples for {(size,cap,cells)}')
    return 'success' if tag is None else ('weights', 'cache', 'context')[tag]


def run(artifact, clang, lld, qemu, cpu):
    digest = sha256(artifact.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError('unknown proof image')
    counter = dict.fromkeys(('weights','context','cache','success'), 0)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        runner = build_linked_runner(artifact, work, clang, lld,
                                     json.loads((HERE/'layout.json').read_text()),
                                     (HERE/'fixture.S').read_text(), digest)
        # These are the two block entries immediately after the linked
        # DCZID_EL0 test. Trace the entries once per call, outside the loops.
        clear_pcs = {0xb8d458: 'zva', 0xb8d48c: 'simd'}
        trace = work / 'clear-path.log'
        args = [qemu, '-cpu', cpu, '-d', 'exec,nochain', '-dfilter',
                ','.join(f'{pc:#x}+4' for pc in clear_pcs), '-D', str(trace), str(runner)]
        for size, cap, cells in cases():
            output = subprocess.run(args, input=struct.pack('<3Q', size, cap, cells),
                                    capture_output=True, check=True, timeout=60)
            case = check_output(output.stdout, size, cap, cells)
            routes = [clear_pcs[int(pc, 16)] for pc in
                      re.findall(r'\[[0-9a-f]+/([0-9a-f]+)/', trace.read_text())]
            wanted = ['zva' if cpu == 'cortex-a53' else 'simd'] * (2 if case == 'success' else 0)
            if routes != wanted:
                raise ValueError(f'expected native clear routes {wanted}, saw {routes}')
            counter[case] += 1
    return {'elf_sha256': digest, 'cpu': cpu, 'clear_path': 'zva' if cpu == 'cortex-a53' else 'simd',
            'cases': counter}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf',type=Path)
    parser.add_argument('--clang',default='clang')
    parser.add_argument('--lld',default='ld.lld')
    parser.add_argument('--qemu',default='qemu-aarch64')
    parser.add_argument('--cpu', choices=('max','cortex-a53'), default='max')
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu, args.cpu), indent=2))
