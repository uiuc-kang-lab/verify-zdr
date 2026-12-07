#!/usr/bin/env python3
"""Check the native certificate's canonical P-384 public-key encoding and span."""
import argparse
import hashlib
import inspect  # Load the standard library before the legacy ELF helpers change sys.path.
import json
from pathlib import Path
import sys

import capstone
import triton

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / 'client-p384-order'), str(HERE.parent / 'client-p384')]
from dispatch import CLIENT, REV, P, integration, selected
from filter import BASE, COMPRESSED, ENTRY, PRIME, SOLVERS, Filter, column, verify
from profile import CALL, PROFILE, control_flow, der_calls, epilogue, extension_failure, handoff, rejected_descriptor
from origin import verify_origin
from width import Counterexample

PARENTS = {
    'proof/client-certificate-links/evidence.json': 'c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc',
    'proof/client-p384-equation/evidence.json': 'b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def image(elf):
    data, _, _ = selected(elf)
    records, _ = integration.native.elf.machine.symbols(data)
    symbols = {r['address']: r['symbol'] for r in records}
    code, routines = {}, {}
    for suffix, pc in (('p384_signature15canonical_point', ENTRY), ('attestation_path7profile', PROFILE)):
        record, = [r for r in records if r['symbol'].endswith(suffix)]
        if record['address'] != pc:
            raise ValueError('unexpected Rust routine address')
        buf = integration.native.elf._linked_data(data, pc, record['size'], 5)
        code.update({pc + i: buf[i:i + 4] for i in range(0, len(buf), 4)})
        routines[suffix] = (pc, buf)
    prime = integration.native.elf._linked_data(data, PRIME, 48, 4)
    if int.from_bytes(prime, 'big') != P or P != 2**384 - 2**128 - 2**96 + 2**32 - 1:
        raise ValueError('different linked prime')
    return code, routines, symbols, prime


def compressed_tag_branch(code, solver):
    m = Filter(code, solver)
    m.input(49)
    m.reg('x1', 49)
    tag = m.mem(BASE, 1, 2, 'tag')
    m.domain.append(m.a.lor([tag == 2, tag == 3]))
    m.run_to(ENTRY, 0x51F04C)
    m.step(0x51F04C)
    m.check(m.reg('pc') == 0x51F050)


def run(elf):
    for path, expected in PARENTS.items():
        if sha((ROOT / path).read_bytes()) != expected:
            raise ValueError(f'changed proof parent {path}')
    code, routines, symbols, prime = image(elf)
    _, predicate = routines['p384_signature15canonical_point']
    _, profile = routines['attestation_path7profile']
    count = control_flow(profile, symbols)
    results = {}
    for name, solver in SOLVERS.items():
        results[name] = verify(code, ENTRY + len(predicate), solver)
        results[name]['profile_prologue'] = verify_origin(code, profile, solver)
        for allowed in (False, True):
            handoff(code, solver, allowed)
        der_calls(code, solver, 0x52294C)
        epilogue(code, solver)
        extension_failure(code, solver)
        for reason in ('absent', 'end mismatch', 'empty', 'unused bits'):
            rejected_descriptor(code, solver, reason)

    # Change only the proof interpreter's local words. These false claims must
    # admit counterexamples under the same original execution premises.
    solver = SOLVERS['Z3']
    controls = {}
    for label, pc, mask, check in (
        ('compressed tag value', 0x51F048, 1 << 10, lambda changed: compressed_tag_branch(changed, solver)),
        ('opposite comparison flag', 0x51F08C, 1 << 12,
         lambda changed: column(changed, solver, COMPRESSED, 'equal', False)),
        ('wrong DER end subtraction', 0x523CD0, 27 << 16, lambda changed: handoff(changed, solver, True)),
    ):
        word = int.from_bytes(code[pc], 'little') ^ mask
        try:
            check({**code, pc: word.to_bytes(4, 'little')})
        except Counterexample:
            controls[label] = 'counterexample'
        else:
            raise ValueError(f'accepted false native predicate: {label}')

    sources = [*HERE.glob('*.py'), HERE.parent / 'client-p384-order/width.py',
               HERE.parent / 'client-p384-order/binding.py', HERE.parent / 'client-p384/dispatch.py',
               ROOT / 'tee/boundary/src/p384_signature.rs', ROOT / 'tee/boundary/src/attestation_path.rs']
    return {
        'schema': 1, 'client_sha256': CLIENT, 'source_revision': REV, 'parents_sha256': PARENTS,
        'inputs_sha256': {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sources},
        'triton_sha256': sha(Path(triton.__file__).read_bytes()),
        'capstone_sha256': sha(Path(capstone._cs._name).read_bytes()),
        'routines': {name: [hex(pc), len(buf), sha(buf)] for name, (pc, buf) in routines.items()},
        'field_prime': {'address': hex(PRIME), 'big_endian': prime.hex()},
        'accepted_encodings': {'49': [2, 3], '97': [4]}, 'other_lengths_accepted': False,
        'zero_coordinate_in_field': True, 'coordinate_upper_bound_inclusive': False,
        'profile': {'filter_call': hex(CALL), 'normal_success': hex(0x523E68),
                    'instructions_in_cfg': count, 'excluded_unused_bits_byte': True,
                    'der_read_tags': [48, 3], 'store_free_return': True,
                    'rejected_descriptors': ['absent', 'end mismatch', 'empty', 'unused bits'],
                    'published_content_and_end_offsets': [368, 376], 'encoded_point_starts_at_content_plus': 1},
        'native_proofs': results, 'negative_controls': controls,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.dumps(run(args.elf), sort_keys=True, indent=2) + '\n'
    if args.check:
        if result != (HERE / 'evidence.json').read_text():
            raise SystemExit('canonical-point receipt differs')
        print('Native certificate public-key filter and admitted span matched.')
    else:
        print(result, end='')
