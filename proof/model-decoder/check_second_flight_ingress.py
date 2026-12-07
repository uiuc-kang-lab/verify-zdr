#!/usr/bin/env python3
"""Qualify the original client's response reader, from recvfrom through the keyed-reader input."""
import argparse
from importlib.metadata import version
from itertools import product
import json
from pathlib import Path
import sys
import tempfile
from types import FunctionType

import check_client_second as previous
import client_second_machine as old_machine
from check_first_flight_client import HERE, ROOT, CLIENT, file_offset, sha
from finish_byte_machine import A, octets
from kv_lifetime_machine import decoded, require
from second_flight_ingress import ENTRY, header, receive, setup
from second_flight_ingress_handoff import continuation, READER
import second_flight_ingress_vectors as vectors

RECORDS = {
    'first_flight_client_evidence.json': 'fb144f445ddbb7bc9cd7af16598552e736fc646d0582545c61fdfd8841a67ddc',
    'first_flight_verdict_evidence.json': 'fcd389e2b7d82e169a2f3445a8a6ecb3ee41441edcd3d804d939c38fd71e346d',
    'client-second-evidence.json': '38a1946f06c63320d1d995bc837c3da4dbfb1a847c352d511166d35c701c27d3',
    'client-open-evidence.json': '95ea223b6819d76158c7e0a0f838bebfa9a16b8aec73127366e0c1212471a945',
    'response-frame-evidence.json': '1b13f95ea3a9165e6170e6e20d34285c2bfa49b545ba166ce2b8f5c3d928843d',
    'framed-responder-owner-evidence.json': '6a9032c748c8a1fc096a988efc270ab3bdbb26b8e930dd4d334604ce1caba0bd',
}


def predecessor(image, record, layouts):
    code = {}
    for name, row in layouts.items():
        pc = int(row['pc'], 16)
        offset = file_offset(image, pc)
        source = image[offset:offset+row['bytes']]
        require(sha(source) == row['sha256'] == record['code'][name], 'changed native client predecessor range '+name)
        code.update(decoded(source, pc))
    checked = []
    class Capture(old_machine.Machine):
        def instruction(self, ins):
            if ins.address in (ENTRY, READER):
                sp = A('stack')
                require(self.x['sp'] == sp and self.x['x19'] == sp.plus(0x1800), 'predecessor stack or result')
                if ins.address == ENTRY:
                    require(self.x['x22'] == A('stream') and self.x['x23'] == self.read(sp.plus(0x60), 8),
                            'wrong live stream or first owned allocation')
                    src = sp.plus(0xb8)
                    require(self.read(src.plus(339), 1) == 3, 'incompatible Started discriminant')
                else:
                    src = self.x['x1']
                    require(self.x['x4'] == sp.plus(0x7e0) and self.x['x30'] == 0x3837f0, 'wrong post-read ABI')
                require(octets(self.read(src.plus(64), 64), 64) == old_machine.STATE1
                        and octets(self.read(src.plus(128), 32), 32) == old_machine.CLIENT_SEED,
                        'client state or ephemeral was replaced between steps')
                checked.append(hex(ins.address))
            return super().instruction(ins)
    original = old_machine.execute
    # Replay the frozen selected-client proof, additionally observing its two
    # machine states where our new universal receive cuts attach.
    execute = FunctionType(original.__code__, dict(original.__globals__, Machine=Capture), original.__name__)
    require(execute(code, 'success', 48) == record['original_success_flow'] and checked == [hex(ENTRY), hex(READER)],
            'different historical client proof')
    return checked


MUTATIONS = (
    ('wrong receive suffix', 0x38363c, '6103198b', 'e1031baa', receive, ('body','progress','checked','installed'), 'recvfrom suffix argument 1'),
    ('wrong socket operation', 0x565a8c, 'e01980d2', 'c01980d2', receive, ('header','progress','direct','installed'), 'Linux recvfrom'),
    ('drop received count', 0x383660, '3900198b', '1f2003d5', receive, ('body','progress','direct','installed'), 'exact cursor advance'),
    ('retry fatal status', 0x383650, '1f0400f1', '1f0800f1', receive, ('body','eintr','checked','cold'), 'EINTR retries'),
    ('wrong EINTR kind', 0x3072fb, '23', '2b', receive, ('body','eintr','direct','cold'), 'wrong Interrupted identity'),
    ('mislabel EOF', 0x3838e8, '68008052', '88008052', receive, ('header','zero','checked','installed'), 'transport failure'),
    ('host endian length', 0x383608, '580bc05a', 'f8031a2a', header, (True,), 'all and only admitted'),
    ('wrong frame error', 0x383618, '88008052', '68008052', header, (False,), 'invalid declared frame'),
    ('emit short body', 0x383698, 'a1390054', '1f2003d5', continuation, ('short',), 'short record drops state before reader'),
    ('truncated tag pointer', 0x3837e8, 'e4831f91', 'e4c31f91', continuation, ('exact',), 'reader handoff argument 4'),
    ('wrong short return', 0x383ec8, '88008052', '68008052', continuation, ('short',), 'returned failure class'),
)


def controls(image):
    results = {}
    for name, pc, old, new, fn, args, expected in MUTATIONS:
        i = file_offset(image, pc)
        size = len(bytes.fromhex(old))
        require(image[i:i+size].hex() == old, 'changed mutation site '+name)
        mutant = image[:i]+bytes.fromhex(new)+image[i+size:]
        try:
            fn(mutant, *args)
        except ValueError as exc:
            require(expected in str(exc), 'different failure for '+name+': '+str(exc))
        else:
            raise ValueError('unrejected mutation '+name)
        results[name] = {'pc': hex(pc), 'required_failure': expected}
    return results


def run(client, original, framed, clang, lld, qemu):
    files = {k: (HERE/k).read_bytes() for k in RECORDS}
    require({k: sha(v) for k,v in files.items()} == RECORDS, 'different selected native qualification')
    records = {k: json.loads(v) for k,v in files.items()}
    writer, responder, ready, opening, frame, _ = (records[k] for k in RECORDS)
    image = client.read_bytes()
    require(sha(image) == CLIENT == writer['client_elf_sha256'] == ready['client_elf'] == opening['selected_elf_sha256']
            and writer['successful_endpoint'] == hex(ENTRY), 'wrong client or send/receive endpoint')
    layout_files = (*previous.client.LAYOUTS, previous.WRITER_LAYOUT, previous.crypto.hkdf.LAYOUT,
                    previous.crypto.PAIRED_LAYOUT, HERE/'client-second-layout.json')
    checked = predecessor(image, ready, {k:v for p in layout_files for k,v in previous.load(p).items()})
    source = {'original': original, 'framed': framed}
    services = {}
    for name, elf in source.items():
        h = sha(elf.read_bytes())
        row = responder['images'][name]
        r = frame['images'][name]
        require(h == row['elf_sha256'] == r['elf_sha256'], 'different service response image')
        for case in ('owned', 'empty'):
            accepted = row['worker']['send_'+case]
            require(accepted['wire_bytes'] == 48 and accepted['endpoint'] == frame['common_machine_replay']['symbols']['frame']['pc']
                    and accepted['calls'] == ['generate', 'write_handshake', 'split'], 'different worker response')
        frame_report = json.dumps({'elf_sha256':h, **frame['common_machine_replay']}, indent=2)+'\n'
        require(sha(frame_report.encode()) == r['machine_report_sha256'], 'different frame writer report')
        services[name] = {'elf_sha256': h, 'first_flight_verdict_row_sha256': sha((json.dumps(row, sort_keys=True, separators=(',',':'))+'\n').encode()),
                          'frame_machine_report_sha256': r['machine_report_sha256'], 'header_hex':'00000030', 'reply_bytes':48}
    native = {}
    for part, mode, event in product(('header','body'), ('checked','direct'), ('progress','zero','eintr','table_error','other_error')):
        for callbacks in (('installed',) if event in ('progress','zero') else ('installed','cold')):
            native['/'.join((part,mode,event,callbacks))] = receive(image, part, event, mode, callbacks)
    transitions = {'initialize':setup(image), 'admitted':header(image,True), 'invalid':header(image,False),
                   'complete_exact':continuation(image,'exact')}
    for case, first, second in product(('short','io_error','invalid_header'),(False,True),(False,True)):
        transitions[f'{case}/{int(first)}{int(second)}'] = continuation(image,case,(first,second))
    with tempfile.TemporaryDirectory() as tmp:
        q = vectors.cases(client,source,Path(tmp),clang,lld,qemu, {k:v['elf_sha256'] for k,v in services.items()} | {'client':CLIENT})
    inputs = {Path(m.__file__).resolve() for m in tuple(sys.modules.values()) if getattr(m,'__file__',None)
              and Path(m.__file__).suffix == '.py' and Path(m.__file__).resolve().is_relative_to(ROOT)}
    inputs.update((*layout_files, HERE.parent/'offer-wire/machine.py', HERE/'client_second_socket.S', HERE/'second_flight_ingress_runtime.S',
                   HERE/'responder-owner-client-layout.json', HERE/'responder_owner_service.S', HERE/'finished-channel-layout.json',
                   previous.STATIC/'client_initiate_record_vectors.S',previous.STATIC/'responder-initial-layout.json'))
    return {'client_elf_sha256':CLIENT, 'services':services, 'qualification_sha256':RECORDS,
            'socket_operation':'recvfrom(fd, base+cursor, length-cursor, 0, NULL, NULL)', 'syscall':207,
            'native_cases':native, 'transitions':transitions, 'observed_caller_cuts':checked, 'controls':controls(image), 'qemu':q,
            'reader_handoff':{'start':hex(ENTRY),'reader':hex(READER),'reader_return':'0x3837f0','body_stack_offset':0x7e0,
                              'declared_lengths_read':[1,48],'required_length':48,'peer_range':[0,32],'tag_range':[32,48],
                              'tag_branch_statement_sha256':opening['theorem_statement_sha256']['CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH']},
            'errors':{'zero_or_terminal_errno':[3,2],'zero_or_oversize_length':[4,2],'short_completed_body':[4,2],
                      'epilogue':'0x383408','original_ret':'0x383428'},
            'scope':'A normal live Started, bounded nonnegative fd, valid stack and disjoint writable objects; Linux returns the next stream bytes on progress and writes no data on zero/error. Ordinary noncancelled execution and drop/deallocation. Identifying the same bytes across endpoints requires faithful ordered delivery.',
            'source_inputs_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sorted(inputs)},
            'tools_sha256':{k:sha(Path(v).read_bytes()) for k,v in [('clang',clang),('lld',lld),('qemu',qemu)]}, 'triton':version('triton-library')}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('client','original','framed'):
        parser.add_argument(key, type=Path)
    for key in ('clang','lld','qemu'):
        parser.add_argument('--'+key, type=Path, required=True)
    print(json.dumps(run(**vars(parser.parse_args())), indent=2, sort_keys=True))
