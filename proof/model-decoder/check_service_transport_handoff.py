#!/usr/bin/env python3
"""Replay service transport ownership on each chosen complete ARM64 image."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys
import tempfile

import capstone
import check_framed_responder_owner as framed
import check_responder_owner as original
from check_decoder import HERE, IMAGES, ROOT, integration
from kv_lifetime_machine import decoded, require
import service_transport_handoff as handoff


PINS = {
    'responder-owner-evidence.json': '84c63443adbed364015d359bc54af3e5614e7175addfb1c05ea55eaabdc0db5b',
    'framed-responder-owner-evidence.json': '6a9032c748c8a1fc096a988efc270ab3bdbb26b8e930dd4d334604ce1caba0bd',
    'transport-open-complete-evidence.json': '4905e5fa73b7849daf2bf0761d6ef7a412d69fa4be5d2fd17bc8fff03c21e6d8',
    'response-record-evidence.json': '70cf64007f2ebf5f3ef976b84195a61afa3896979bcec602b7d3faa11494eb98',
    'transport-seal-evidence.json': '249430051600fa80c856bdedd20c40023868860d1933054e90cdb5c7c26b98f0',
    'response-frame-evidence.json': '1b13f95ea3a9165e6170e6e20d34285c2bfa49b545ba166ce2b8f5c3d928843d',
    'accepted-socket-evidence.json': '8dffe5dace484e51e6ac2c0aded0ffa9f51b515aa1f848f78d361978faca116b',
    'service_receipt_evidence.json': '29ac74ba5b2b616deb1e8693868eb4866f9eba6dee4ec11ca8d217d4fa4e5da5',
    'response_digest_evidence.json': '924e20a68823777872e8d881a3bdb5b458c4996539fb43ce633e935b803edb55',
}
MODES = ('short_request', *(f'bad_magic_{i}' for i in range(4)), 'bad_budget', 'utf8_error',
         'chat_error', 'completed', 'cancelled', 'overcount', 'auth_failure', 'invalid_type')
RECEIPTS = ('match', 'short', *(f'mismatch_{i}' for i in range(4)))
# Semantic controls on a private decoded copy. Each must reach the named
# obligation, rather than succeeding because an unrelated route stopped.
NOP = 0xd503201f
CONTROLS = (
    ('omit receive-key retirement', 0xb08054, 0xd63f0380, NOP, 'inbound retirement did not clear'),
    ('install the receive slot for outgoing response', 0xb0e300, 0xaa1803e1, 0x91008301, 'send flags and key address must belong to own Split object'),
    ('omit send consumption', 0xb0e30c, 0x39046308, NOP, 'channel spend and live flags'),
    ('omit send setter', 0xb0e33c, 0xd63f0360, NOP, 'public seal must receive complete T2'),
    ('nonce one', 0xb0e34c, 0xaa1f03e1, 0xd2800021, 'send ABI length, key, zero nonce'),
    ('wrong associated data size', 0xb0e350, 0xaa1f03e3, 0xd2800023, 'send ABI length, key, zero nonce'),
    ('encrypt response capacity', 0xb0e358, 0xaa1703e5, 0xaa1303e5, 'send ABI length, key, zero nonce'),
    ('omit last request ID byte', 0xb4c1fc, 0x390022a8, NOP, 'wrong encrypted response header'),
    ('omit outgoing key retirement', 0xb0e37c, 0xd63f0360, NOP, 'send key not cleared before frame'),
    ('substitute response endpoint', 0xb05d18, 0xf9409fe0, 0xf9401fe0, 'response uses a different socket'),
    ('write plaintext buffer', 0xb05d1c, 0xaa1703e1, 0xaa1603e1, 'response uses a different socket or ciphertext extent'),
    ('substitute receipt endpoint', 0xb05d54, 0xf9409fe1, 0xf9401fe1, 'receipt read uses a different socket'),
    ('hash plaintext buffer', 0xb05d80, 0xaa1703e1, 0xaa1603e1, 'receipt hash uses different ciphertext'),
    ('hash wrong length', 0xb05d84, 0xaa1803e2, 0xd2800042, 'receipt hash uses different ciphertext'),
)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def records():
    out = {}
    for path, digest in PINS.items():
        raw = (HERE / path).read_bytes()
        require(sha(raw) == digest, 'unrecognized predecessor ' + path)
        out[path] = json.loads(raw)
    return out


def bind(elf, profile, proofs, work):
    image = elf.read_bytes()
    digest = sha(image)
    require(digest == IMAGES[('original', 'framed').index(profile)], 'incorrect full service ELF for ' + profile)
    if profile == 'original':
        code, _ = original.bind(elf, work)
        origin = 'responder-owner-evidence.json'
    else:
        code, _, _, measured = framed.bind(elf, work)
        framed.check_snapshots(measured, framed.read(framed.CONSTRUCTOR)['bound_images'])
        origin = 'framed-responder-owner-evidence.json'
    require(proofs[origin]['service_elf'] == digest, 'different responder owner')
    linked = integration.native.elf._linked_data
    record = proofs['response-record-evidence.json']['machine']['symbols']['record']
    raw = linked(image, int(record['pc'], 16), record['bytes'], 5)
    require(sha(raw) == record['sha256'], 'different response encoder')
    code.update(decoded(raw, handoff.RECORD))
    comparison = linked(image, handoff.COMPARE, 40, 5)
    code.update(decoded(comparison, handoff.COMPARE))
    const = linked(image, handoff.ZERO, 32, 4)
    require(const == bytes(32), 'unexpected key retirement data')
    constants = {(handoff.ZERO, 16): 0, (handoff.ZERO+16, 16): 0,
                 (0x2004f0, 16): int.from_bytes(linked(image, 0x2004f0, 16, 4), 'little')}
    table = linked(image, original.owner.CIPHER_TABLE, 64, 6, relro=True)
    require(struct.unpack('<8Q', table)[4:7] == (handoff.SET, handoff.SEAL, handoff.OPEN), 'different cipher dispatch')
    constants[original.owner.CIPHER_TABLE+40, 8] = handoff.SEAL
    for pc, reg in ((0xb08044, 'x9'), (0xb0e364, 'x8')):
        require(code[pc].mnemonic == 'blr' and code[pc].op_str == reg, 'different native transport callsite')
    def row(path):
        v = proofs[path]['images'][profile]
        require(v['elf_sha256'] == digest, 'different '+path+' profile')
        return v
    aead = row('transport-seal-evidence.json')
    opening = row('transport-open-complete-evidence.json')
    response = row('response-record-evidence.json')
    wire = row('response-frame-evidence.json')
    receipt = row('service_receipt_evidence.json')
    require(receipt['frame_machine_report_sha256'] == wire['machine_report_sha256'], 'different receipt response writer')
    sock, = [v for v in proofs['accepted-socket-evidence.json']['images'] if v['image'] == digest]
    fds = sock['machine']['worker']
    require((fds['endpoint_spill'], fds['request_reader'], fds['response_writer'], fds['receipt_reader'],
             fds['unclassified_store_sites']) == ('0x138', '0xb05c8c', '0xb05d28', '0xb05d6c', 0),
            'different accepted stream ownership cuts')
    numerical = proofs['response_digest_evidence.json']['profiles'][profile]
    require(numerical['elf_sha256'] == digest and numerical['entry'] == hex(handoff.HASH)
            and numerical['receipt_return'] == '0xb05d8c'
            and numerical['entry_bytes_sha256'] == receipt['linked_hash_sha256']
            and len(numerical['length_partitions']) == 102, 'different response digest provider')
    return code, constants, proofs[origin]['trace'], {
        'elf_sha256': digest, 'origin_sha256': PINS[origin], 'cipher_table_sha256': sha(table),
        'open_report_sha256': opening['proof_report_sha256'], 'record_report_sha256': response['machine_report_sha256'],
        'seal_report_sha256': aead['static_report_sha256'], 'response_frame_sha256': wire['machine_report_sha256'],
        'receipt_digest_provider_sha256': numerical['entry_bytes_sha256'], 'receipt_compare_sha256': sha(comparison),
    }


def check(elf, name, proofs):
    with tempfile.TemporaryDirectory() as tmp:
        code, const, prefix, result = bind(elf, name, proofs, Path(tmp))
    paths = {}
    for mode in MODES:
        for receipt in (('unreached',) if mode in ('auth_failure', 'invalid_type') else RECEIPTS):
            row = handoff.trace(code, const, mode, receipt)
            require(row['owner_prefix'] == prefix, 'different measured responder prefix')
            pcs = row['continuation_pcs']
            trace = b''.join(struct.pack('<Q', p) + bytes(code[p].bytes) for p in pcs)
            paths[mode+'/'+receipt] = {
                'native_steps': len(pcs), 'instruction_trace_sha256': sha(trace),
                'record_status': row['record_status'], 'end': row['receipt_endpoint'],
            }
    rejected = {}
    for label, pc, old, new, reason in CONTROLS:
        require(int.from_bytes(code[pc].bytes, 'little') == old, 'different control site '+label)
        changed = code | decoded(new.to_bytes(4, 'little'), pc)
        try:
            handoff.trace(changed, const, 'completed', compact=True)
        except ValueError as exc:
            require(reason in str(exc), f'{label} failed outside intended obligation: {exc}')
            rejected[label] = {'pc': hex(pc), 'failed_obligation': reason}
        else:
            raise ValueError('undetected substituted instruction '+label)
    return result | {'owner_steps': prefix['steps'], 'cuts': paths, 'semantic_controls': rejected}


def run(original_elf, framed_elf):
    proofs = records()
    profiles = {name: check(path, name, proofs) for name, path in (('original', original_elf), ('framed', framed_elf))}
    sources = {Path(__file__).resolve(), *(Path(m.__file__).resolve() for m in tuple(sys.modules.values())
               if getattr(m, '__file__', None) and Path(m.__file__).suffix == '.py' and Path(m.__file__).resolve().is_relative_to(ROOT))}
    return {'profiles': profiles, 'predecessor_sha256': PINS,
            'source_inputs_sha256': {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(sources)},
            'capstone': capstone.__version__,
            'abi': {'receive_key': 'T1', 'send_key': 'T2', 'nonce': 0, 'ad_bytes': 0,
                    'received_request_wire_bytes': [25, 16417], 'sent_response_wire_bytes': [26, 61466],
                    'request_open_call': '0xb08044', 'public_request_open': hex(handoff.OPEN), 'request_open_return': '0xb08048',
                    'response_seal_call': '0xb0e364', 'public_response_seal': hex(handoff.SEAL),
                    'response_seal_return': '0xb0e368', 'response_writer': '0xb05d28',
                    'receipt_reader': '0xb05d6c', 'receipt_hash': '0xb05d88',
                    'receipt_accept': '0xb05da4', 'receipt_protocol_error': 4}}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('original', type=Path)
    ap.add_argument('framed', type=Path)
    args = ap.parse_args()
    print(json.dumps(run(args.original, args.framed), sort_keys=True, indent=2))
