#!/usr/bin/env python3
"""Verify the framed worker's responder owner and its first application-record key."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import sys
import tempfile

import check_finished_channel as finish
import check_responder_owner as original
import check_transport_open_complete as opening
from check_decoder import HERE, IMAGES, ROOT, integration
from check_responder_initial_vectors import check_literals
import framed_owner_vectors as vectors
from kv_lifetime_machine import decoded, require

FRAMED = IMAGES[1]
CLIENT = '4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'
STATIC = original.STATIC
CONSTRUCTOR = STATIC / 'native-responder-constructor-evidence.json'
AGREEMENT = STATIC / 'native-honest-handshake-evidence.json'
INTEGRATION = STATIC / 'integration-evidence.json'
STANDARD_WRITER = STATIC / 'client-standard-writer-evidence.json'
FIRST = HERE / 'responder-owner-evidence.json'
OFFER = ROOT / 'proof/offer-wire/evidence.json'
COMPLETE = HERE / 'transport-open-complete-evidence.json'
ACCEPTED = HERE / 'accepted-request-evidence.json'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def check_snapshots(measured, recorded):
    require(measured == recorded, 'framed native inputs differ from the joint constructor/handshake proof')


def bind(elf, work):
    data = elf.read_bytes()
    require(sha(data) == FRAMED, 'expected the complete selected framed service ELF')
    _, code = finish.bind(elf, work)
    layout = read(HERE / 'responder-owner-layout.json') | read(STATIC / 'responder-initial-layout.json')
    layout.update(serve=read(HERE / 'chat-input-layout.json')['serve'], channel=original.OPEN_LAYOUT,
                  cipher_set=read(STATIC / 'primitive-layout.json')['cipher_set'])
    # The framed crate emits Xs4 instead of Xs3 for these two impl methods.
    # bind_code checks the complete resulting symbol names, PCs, sizes and body digests.
    for key in ('server_generate', 'build_responder'):
        name = layout[key]['symbol']
        require(name.startswith('_RNvXs3_'), 'unexpected baseline constructor or generator symbol')
        layout[key]['symbol'] = '_RNvXs4_' + name[len('_RNvXs3_'):]
    extra = work / 'owner'
    extra.mkdir()
    integration.bind_code(elf, extra, FRAMED, layout)
    for name, info in layout.items():
        code.update(decoded((extra / (name + '.bin')).read_bytes(), int(info['pc'], 16)))
    check_literals(data, layout['build_responder'])
    model = original.owner
    table = integration.native.elf._linked_data(data, model.CIPHER_TABLE, 64, 6, relro=True)
    require(struct.unpack('<8Q', table)[4:7] == (model.CIPHER_SET, 0xb42330, model.DECRYPT),
            'unexpected framed cipher dispatch table')

    # The two directories in the original joint HOL run contain 59 and 60 snapshots.
    # Reconstruct every file from this ELF with the same manifest and fixed-address
    # data readers. Whole-file hashes, Rust symbol names and unrelated image data differ.
    blobs = {p.name: sha(p.read_bytes()) for p in work.glob('*.bin')}
    ctor = sha((extra / 'build_responder.bin').read_bytes())
    measured = {'images100/' + k: v for k, v in blobs.items()}
    measured.update({'images115/' + k: v for k, v in (blobs | {'build_responder.bin': ctor}).items()})
    for path in (CONSTRUCTOR, AGREEMENT):
        prior = read(path)
        require(prior['elf_sha256'] == IMAGES[0] and len(measured) == 119, 'unexpected source qualification')
        check_snapshots(measured, prior['bound_images'])
    constants = {k: layout['build_responder'][k] for k in ('protocol_name_low', 'protocol_name_high')}
    bindings = {'native_snapshot_count': len(measured), 'native_snapshots_sha256': finish.digest_map(measured),
                'endpoint_constant_count': 20, 'endpoint_constants_sha256': finish.HANDSHAKE_CONSTANTS,
                'constructor_literals': constants, 'owner_entries': {k: {f: row[f] for f in ('symbol','pc','bytes','sha256')}
                                                                  for k, row in layout.items()},
                'cipher_table_sha256': sha(table)}
    return code, layout, bindings, measured


def run(elf, client, clang, lld, qemu):
    require(sha(client.read_bytes()) == CLIENT, 'wrong paired client executable')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        code, layout, bindings, measured = bind(elf, work)
        trace = original.owner.run(code, original.owner.Extents(tuple(range(1, 16385))),
                                   original.owner.Extents(tuple(range(25, 16418))))
        controls = original.controls(code)
        changed = measured | {'images115/build_responder.bin': measured['images115/dalek_mul.bin']}
        try:
            check_snapshots(changed, read(CONSTRUCTOR)['bound_images'])
        except ValueError as err:
            controls['substituted_constructor_snapshot'] = str(err)
        else:
            raise ValueError('accepted unrelated constructor input')
        concrete = vectors.run(elf, client, work, FRAMED, layout, clang, lld, qemu)

    baseline = read(FIRST)
    expected = {}
    for path, names in (
            (CONSTRUCTOR, ('CANDIDATE_RESPONDER_VERIFIED_INITIAL_STATE',)),
            (AGREEMENT, ('CANDIDATE_NOISE_READER_VERIFIED_RETURN','CANDIDATE_NOISE_WRITER_VERIFIED_RETURN',
                         'CANDIDATE_NOISE_HONEST_HANDSHAKE','DALEK_HONEST_SHARED')),
            (STANDARD_WRITER, ('CLIENT_WRITER_STANDARD_RETURN',))):
        record = read(path)
        require(record['elf_sha256'] == (CLIENT if path == STANDARD_WRITER else IMAGES[0]), 'wrong prior image')
        expected.update({k: record['statement_sha256'][k] for k in names})
    integrated = read(INTEGRATION)['accepted_replay']
    expected['CANDIDATE_NOISE_SPLIT_NATIVE'] = integrated['all_statements_sha256']['CANDIDATE_NOISE_SPLIT_NATIVE']
    require(expected == baseline['upstream_statements'] and integrated['service_elf_sha256'] == IMAGES[0] and
            read(CONSTRUCTOR)['joint_kernel_log_sha256'] == read(AGREEMENT)['joint_kernel_log_sha256'],
            'different upstream proof statements, Split or joint execution')
    app = opening.run(elf, HERE / 'snow-open-complete-kernel.log.gz', True)
    joined = read(COMPLETE)
    open_report = (json.dumps(app, indent=2) + '\n').encode()
    require(app['elf_sha256'] == FRAMED and sha(open_report) == joined['images']['framed']['proof_report_sha256'],
            'different framed public open report')
    offer = read(OFFER)
    row, common = offer['profiles']['framed'], offer['shared_result']
    offer_log = (json.dumps({'profile':'framed', 'service_sha256':FRAMED, **common}, sort_keys=True, indent=2) + '\n').encode()
    require(row['service_sha256'] == FRAMED and common['client_sha256'] == CLIENT and
            sha(offer_log) == row['complete_cli_sha256'], 'different framed serialized offer')
    [worker] = [r for r in read(ACCEPTED)['images'] if r['elf_sha256'] == FRAMED]
    require(worker['machine']['obligations']['channel_opens_completed_frame.effect'] == 'unsat',
            'framed first application handoff missing')

    sources = {Path(m.__file__).resolve() for m in tuple(sys.modules.values()) if getattr(m, '__file__', None)
               and Path(m.__file__).resolve().is_relative_to(ROOT) and Path(m.__file__).suffix == '.py'}
    sources.update((Path(__file__).resolve(), CONSTRUCTOR, AGREEMENT, INTEGRATION, STANDARD_WRITER, FIRST, OFFER, COMPLETE, ACCEPTED,
                    HERE/'finished-channel-evidence.json', HERE/'snow-open-complete-kernel.log.gz',
                    HERE/'responder_owner_service.S', HERE/'framed_owner_open.S',
                    STATIC/'client_initiate_record_vectors.S', HERE/'responder-owner-layout.json',
                    HERE/'chat-input-layout.json', finish.LAYOUT, STATIC/'responder-initial-layout.json',
                    integration.LAYOUT, finish.handshake.primitives.LAYOUT, finish.handshake.writer.boundaries.DH_LAYOUT,
                    finish.handshake.writer.public.LAYOUT, finish.handshake.scalar.edwards.LAYOUT,
                    *vectors.client.LAYOUTS, vectors.WRITER_LAYOUT))
    return {'service_elf': FRAMED, 'client_elf': CLIENT, 'profile': 'framed',
            'scope': 'Successful framed worker and owned responder state through first Channel::open, '
                     'with T1 in the cipher receiver, nonce zero and empty AD at the public Snow method.',
            'ranges': {'evidence_inclusive':[1,16384], 'issued_offer_document_inclusive':[1,12262],
                       'request_wire_inclusive':[25,16417]},
            'native_bindings': bindings, 'reference_service_elf': IMAGES[0], 'upstream_statements': expected,
            'reference_joint_log_sha256': read(CONSTRUCTOR)['joint_kernel_log_sha256'],
            'trace': trace, 'mutation_diagnostics': controls, 'framed_vectors': concrete,
            'offer_wire_report_sha256': row['complete_cli_sha256'],
            'open_report_sha256': joined['images']['framed']['proof_report_sha256'],
            'open_statement_sha256': app['statements_sha256']['CANDIDATE_SNOW_OPEN_PUBLIC'],
            'sources': {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(sources)},
            'tool_sha256': {k: sha(Path(shutil.which(v)).read_bytes()) for k,v in
                            (('clang',clang),('lld',lld),('qemu',qemu))}}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('service', type=Path)
    p.add_argument('client', type=Path)
    for k,v in (('clang','clang'),('lld','ld.lld'),('qemu','qemu-aarch64')):
        p.add_argument('--' + k, default=v)
    a = p.parse_args()
    print(json.dumps(run(a.service, a.client, a.clang, a.lld, a.qemu), indent=2))
