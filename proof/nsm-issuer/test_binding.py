#!/usr/bin/env python3
"""Check independently rehashed, single-change ELF controls against the binding rules."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import tempfile

spec = importlib.util.spec_from_file_location('issuer_profile', Path(__file__).with_name('check.py'))
profile = importlib.util.module_from_spec(spec)
spec.loader.exec_module(profile)


def file_offset(data, address):
    # Resolve both read-only and executable PT_LOAD mappings, not symbols or DWARF.
    phoff = struct.unpack_from('<Q', data, 32)[0]
    entsize, count = struct.unpack_from('<HH', data, 54)
    for i in range(count):
        kind, _, offset, vaddr, _, size, _, _ = struct.unpack_from('<IIQQQQQQ', data, phoff + i * entsize)
        if kind == 1 and vaddr <= address < vaddr + size:
            return offset + address - vaddr
    raise ValueError(f'No file-backed PT_LOAD at {address:#x}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    args = parser.parse_args()
    data = args.elf.read_bytes()
    layout = json.loads(profile.LAYOUT.read_text())
    cases = (
        ('poison guard',      0xb139a4 + 28,  'unexpected linked instructions for nsm_evidence'),
        ('binding copy',      0xb139a4 + 96,  'unexpected linked instructions for nsm_evidence'),
        ('response tag',      0xb139a4 + 128, 'unexpected linked instructions for nsm_evidence'),
        ('serde field offset',0xb33ae8 + 876, 'unexpected linked instructions for nsm_serialize'),
        ('ioctl size',        0xb13ed0 + 328, 'unexpected linked instructions for nsm_driver'),
        ('SVC instruction',   0xb8917c + 48,  'Selected ioctl cutpoint must be SVC 0'),
        ('request length',    0x200480,        'Wrong NSM read-only constant'),
        ('field name',        0x5ef6a5,        'Wrong NSM read-only constant'),
        ('CBOR null',         0x5ef84d,        'Wrong NSM read-only constant'),
    )
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        path = work / 'fixture.elf'
        # A changed executable may explicitly select its own overall SHA-256.
        # The per-symbol instructions and their actual mapped constants must still match.
        profile.integration.bind_code(args.elf, work, hashlib.sha256(data).hexdigest(), layout)
        profile.constants(data)
        for name, address, expected in cases:
            changed = bytearray(data)
            changed[file_offset(data, address)] ^= 1
            path.write_bytes(changed)
            try:
                profile.constants(changed)
                profile.integration.bind_code(path, work, hashlib.sha256(changed).hexdigest(), layout)
            except ValueError as error:
                if expected not in str(error):
                    raise
            else:
                raise AssertionError(f'Unrejected change to {name}')
            print(f'Rejected {name}', flush=True)
    print(f'{len(cases)} linked-image controls rejected')


if __name__ == '__main__':
    main()
