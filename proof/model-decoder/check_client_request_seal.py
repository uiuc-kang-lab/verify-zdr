#!/usr/bin/env python3
"""Replay numerical client request encryption at the selected native addresses."""
import argparse
from importlib.metadata import version
import json
from pathlib import Path
import struct
import tempfile

from check_client_response_open import bind, checked_bytes, read_json, TRANSCRIPT
from check_first_flight_client import HERE, ROOT, CLIENT, file_offset, sha
from check_large_zero import solve
from check_transport_seal import MUTANTS
from client_request_seal import (
    SEAL, ENCRYPT, DETACHED, AFTER_ENCRYPT, CALL_RETURN, MIN_RECORD, MAX_RECORD,
    SET, STREAM, client_pc, encrypt_claims, payload_tail, public_adapter, one_time_key,
)
from client_response_stream import zero_bulk
from first_max_machine import bv, decode, eq
from prefill_machine import declarations, rd, uf_declarations
from kv_lifetime_machine import require

GROUP = ROOT / 'experiments/static-sha256'
WRITER = GROUP / 'client-writer-layout.json'
SNOW = GROUP / 'client-snow-crypto-layout.json'
MARKERS = HERE / 'client_request_seal_hol.json'
PARENTS = (HERE / 'client_response_open_evidence.json', HERE / 'transport-seal-evidence.json', TRANSCRIPT)
UNITS = {'aead_noise_encrypt':'client_snow_encrypt', 'aead_detached_encrypt':'client_detached_encrypt'}


def snow_checks(binary, solver):
    layouts = read_json(WRITER) | read_json(SNOW)
    raw = {k:checked_bytes(binary, layouts[name]) for k,name in UNITS.items()}
    pcs = {k:int(layouts[name]['pc'],16) for k,name in UNITS.items()}
    ofs = file_offset(binary,0x201200)
    sigma = binary[ofs:ofs+16]
    require(sigma == b'expand 32-byte k','changed client ChaCha constant')

    def check(code, only=None):
        programs = {k:decode(value,pcs[k]) for k,value in code.items()}
        names, cuts = encrypt_claims(programs)
        header = uf_declarations() + '(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n' + declarations(names)
        header += '(assert ' + eq(rd(bv(0x201200),128), bv(int.from_bytes(sigma,'little'),128)) + ')\n'
        if only:
            cuts = {only:cuts[only]}
        query = ''.join(f'(push)(assert {v})(check-sat)(pop)\n' for v in cuts.values())
        return dict(zip(cuts,solve(solver,header+query),strict=True))

    cuts = check(raw)
    invalid = [k for k,value in cuts.items() if value != ('sat' if k.endswith('.reachable') else 'unsat')]
    require(not invalid,'client encryption obligations failed '+str(invalid))
    rejected = {}
    for label,unit,service_pc,replacement,goal in MUTANTS:
        if unit not in UNITS:
            continue
        pc = client_pc(service_pc)
        changed = bytearray(raw[unit])
        old, = struct.unpack_from('<I',changed,pc-pcs[unit])
        require(old != replacement,'unchanged negative control '+label)
        struct.pack_into('<I',changed,pc-pcs[unit],replacement)
        require(check(raw | {unit:changed},goal)[goal]=='sat','accepted negative control '+label)
        rejected[label] = {'pc':hex(pc),'counterexample':goal}
    return cuts, rejected


def verified_leaves(images):
    common, statements = bind(images)
    archive = read_json(TRANSCRIPT)['all_statements_sha256']
    additional = read_json(MARKERS)
    require(set(additional)=={'CANDIDATE_MEMSET_BOUNDED_ZERO','CANDIDATE_POLY1305_FINAL_WRAPPER',
                              'CANDIDATE_POLY1305_KEY'},'wrong set of additional leaves')
    for name,term in additional.items():
        require(sha(term.encode()) == archive[name] and term.startswith('|- forall ') and
                term.count('ensures arm')==1,'changed kernel statement '+name)
    selected = ('CANDIDATE_CHACHA20_BULK_SUBROUTINE','CANDIDATE_CHACHA20_BLOCK','CANDIDATE_POLY1305_PROC_BLOCK',
                'CANDIDATE_MUSL_MEMCPY','POLY1305_FULL_BLOCK_MAC')
    used = {k:statements[k] for k in selected} | {k:archive[k] for k in additional}
    layouts = read_json(WRITER) | read_json(SNOW)
    symbols = {k:common[k] for k in ('memcpy','memset','poly_proc','poly_key','poly_block','poly_finalize','poly_final',
                                      'chacha_apply','chacha_block','aead_stream_drop','client_stream_apply','client_snow_cipher_set')}
    symbols.update({k:layouts[k] for k in ('client_writer_seal','client_snow_encrypt','client_detached_encrypt')})
    expected = {'client_writer_seal':SEAL,'client_snow_encrypt':ENCRYPT,'client_detached_encrypt':DETACHED,
                'poly_finalize':0x517b04,'poly_final':0x517b44,'poly_key':0x517c68,'memset':0x56c480}
    for name,pc in expected.items():
        require(int(symbols[name]['pc'],16)==pc,'changed numerical entry '+name)
    for row in symbols.values():
        checked_bytes(images['client'],row)
    return symbols,used


def adapter_controls(image):
    controls = [
        ('return_plaintext_from_adapter',0x513964,'e00313aa','e00314aa',True,
         'public seal returns exact combined length'),
        ('retire_with_wrong_pointer',0x513948,'21000d91','21200d91',True,
         'retire original cipher object using zero key argument 1'),
    ]
    result = {}
    for name,pc,old,new,ok,diagnostic in controls:
        offset = file_offset(image,pc)
        require(image[offset:offset+4].hex()==old,'changed adapter control site '+name)
        changed = image[:offset] + bytes.fromhex(new) + image[offset+4:]
        try:
            public_adapter(changed,ok)
        except ValueError as exc:
            require(diagnostic in str(exc),'unexpected adapter diagnostic '+str(exc))
        else:
            raise ValueError('accepted altered adapter '+name)
        result[name] = {'pc':hex(pc),'diagnostic':diagnostic}
    return result


def run(client, original, framed, solver, clang, lld, qemu):
    import sys
    from client_request_seal import drop_stream
    from client_request_seal_vectors import run as native

    images = {k:p.read_bytes() for k,p in [('client',client),('original',original),('framed',framed)]}
    symbols, statements = verified_leaves(images)
    hashes = {k:sha(v) for k,v in images.items()}
    previous = read_json(PARENTS[0])
    service = read_json(PARENTS[1])
    require(previous['client_elf_sha256']==hashes['client'] and all(
            service['images'][role]['elf_sha256']==previous['service_elf_sha256'][role]==hashes[role]
            for role in ('original','framed')), 'incompatible parent images')
    binary = images['client']
    cuts, controls = snow_checks(binary,solver)
    controls.update(adapter_controls(binary))
    traces = {'public/exact_count':public_adapter(binary,True),
              'public/wrong_count':public_adapter(binary,False),
              'chacha/block_zero_key':one_time_key(binary), 'chacha/zero_bulk':zero_bulk(binary),
              'chacha/drop_stream':drop_stream(binary)}
    for r in range(64):
        traces[f'chacha/payload_tail/{r}'] = payload_tail(binary,r)
    with tempfile.TemporaryDirectory() as work:
        executed = native(client,Path(work),clang,lld,qemu)
    # Capture the complete local Python import closure of this standalone command.
    files = {Path(m.__file__).resolve() for m in list(sys.modules.values()) if getattr(m,'__file__',None)
             and Path(m.__file__).suffix=='.py' and Path(m.__file__).resolve().is_relative_to(ROOT)}
    files.update([Path(__file__).resolve(), WRITER,SNOW,MARKERS,HERE/'client_request_seal_fixture.S',
                  HERE/'client_response_open_hol.json',HERE/'client-open-evidence.json',
                  HERE/'client_application_verdict_evidence.json',HERE/'transport-open-complete-evidence.json',
                  HERE/'snow-open-complete-kernel.log.gz',HERE/'client-open-kernel.log.gz',
                  HERE/'client-second-layout.json',ROOT/'tee/boundary/src/composition.rs',
                  ROOT/'tee/boundary/src/effects.rs',ROOT/'tee/nitro/src/config.rs',ROOT/'tee/nitro/src/protocol.rs',
                  GROUP/'chacha_native_bulk.ml',GROUP/'poly1305_blocks.ml'])
    return {
        'client_elf_sha256':hashes['client'], 'service_elf_sha256':{k:hashes[k] for k in ('original','framed')},
        'interface':{'caller':'0x38408c','call_instruction':'0x3840b0','entry':hex(SEAL),'snow_entry':hex(ENCRYPT),
                     'cipher_set':hex(SET),'detached':hex(DETACHED),'payload_stream':hex(STREAM),
                     'after_encrypt':hex(AFTER_ENCRYPT),'return_to':hex(CALL_RETURN),
                     'key_direction':'T1','nonce':0,'ad_bytes':0,'payload_counter':1,'one_time_key_counter':0},
        'lengths':{'minimum_plaintext':MIN_RECORD,'maximum_plaintext':MAX_RECORD,'tag_bytes':16,
                   'minimum_wire_body':MIN_RECORD+16,'maximum_wire_body':MAX_RECORD+16},
        'parents_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in PARENTS},
        'hol_statement_sha256':statements, 'symbols':symbols, 'snow_queries':cuts, 'traces':traces,
        'controls':controls, 'executed':executed,
        'input_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sorted(files)},
        'tools_sha256':{k:sha(p.read_bytes()) for k,p in [('solver',solver),('clang',clang),('lld',lld),('qemu',qemu)]},
        'triton':version('triton-library'),'capstone':version('capstone'),'cryptography':version('cryptography'),
        'scope':'Composition of exact HOL Light arithmetic and copy leaves with symbolic native cutpoints. '
                'Fresh established channel, selected cipher vtable, T1, disjoint input and output, '
                'adequate output capacity and aligned live stack. Independent caller evidence supplies '
                'the lifecycle, serialized request bytes and source of T1. Network transfer is external.'}


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('client','original','framed'):
        parser.add_argument(name,type=Path)
    for name in ('solver','clang','lld','qemu'):
        parser.add_argument('--'+name,type=Path,required=True)
    print(json.dumps(run(**vars(parser.parse_args())),indent=2,sort_keys=True))
