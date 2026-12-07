#!/usr/bin/env python3
"""Qualify nonempty ARM64 response authentication using exact HOL leaves and client cutpoints."""
import argparse
import gzip
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import re
import sys
import tempfile

from check_first_flight_client import HERE, ROOT, CLIENT, file_offset, sha
from client_response_open import route
from client_response_auth import entry, block, tail as mac_tail
from client_response_stream import zero_bulk, tail as stream_tail
from client_response_open_vectors import run as vectors
from kv_lifetime_machine import require

TRANSCRIPT=ROOT/'experiments/static-sha256/noise-transcript-evidence.json'
PRIOR=HERE/'client-open-evidence.json'
COPY=HERE/'transport-open-complete-evidence.json'
CALLER=HERE/'client_application_verdict_evidence.json'
MARKERS=HERE/'client_response_open_hol.json'
LEAVES={
    'CANDIDATE_CHACHA20_BULK_SUBROUTINE':('chacha_apply',0x5169f0),
    'CANDIDATE_CHACHA20_BLOCK':('chacha_block',0x5167b0),
    'CANDIDATE_POLY1305_FINAL':('poly_final',0x517b44),
    'CANDIDATE_POLY1305_PROC_BLOCK':('poly_block',0x5179e0),
    'CANDIDATE_MUSL_MEMCPY':('memcpy',0x56c2f0),
}
SAME=('memcpy','memset','chacha_apply','chacha_block','poly_key','poly_proc','poly_block','poly_finalize','poly_final','aead_stream_drop','client_tag_byte')
CLIENT_NAMES={'aead_noise_decrypt':'client_decrypt','aead_detached_decrypt':'client_detached_decrypt',
              'aead_stream_apply':'client_stream_apply','dalek_black_box':'client_tag_byte'}
MUTATIONS=(
    ('substitute_nonce',0x513828,'e10318aa','210080d2',route,True,'decrypt complete protected response argument 1'),
    ('copy_private_destination',0x514578,'e10304aa','e10306aa',route,True,'copy just the ciphertext argument 1'),
    ('use_counter_zero_for_plaintext',0x514768,'28008052','08008052',route,True,'fresh counter-one key and nonce'),
    ('wrong_block_countdown',0x516e84,'5a4300f1','5a2300f1',block,False,'strictly decreased block countdown'),
    ('authenticate_ad_length_twice',0x516ed0,'f75300a9','f75f00a9',mac_tail,9,'exact little-endian AD and ciphertext lengths'),
    ('return_key_byte_without_ciphertext_xor',0x5175f4,'8b010b4a','eb030c2a',stream_tail,1,'each emitted tail byte'),
    ('suppress_authentic_result',0x513880,'20008052','00008052',route,True,'adapter Boolean tag result'),
    ('retire_with_different_constant',0x51384c,'21000d91','21200d91',route,False,'retire receive key in same object argument 1'),
)


def read_json(path):return json.loads(path.read_bytes())


def full_log(path):
    return gzip.decompress(path.read_bytes()).decode()


def checked_bytes(data,row):
    pc=int(row['pc'],16)
    off=file_offset(data,pc)
    raw=data[off:off+row['bytes']]
    require(len(raw)==row['bytes'] and sha(raw)==row['sha256'],f'wrong linked code at {pc:#x}')
    return raw


def bind(images):
    trusted,copy,up=read_json(PRIOR),read_json(COPY),read_json(CALLER)
    original=trusted['verified_symbols']
    binary=images['client']
    require(sha(binary)==trusted['selected_elf_sha256']==up['client_elf_sha256']==CLIENT,'wrong selected client image')
    symbols={key:original[key] for key in (*SAME,'client_open','client_decrypt','client_detached_decrypt','client_stream_apply','client_snow_cipher_set')}
    for row in symbols.values():checked_bytes(binary,row)
    for role in ('original','framed'):
        data=images[role]
        require(sha(data)==copy['images'][role]['elf_sha256']==up['services'][role]['elf_sha256'],'different selected service')
        for k,row in copy['common_results']['native_symbols'].items():
            raw=checked_bytes(data,row)
            client_key=CLIENT_NAMES.get(k,k)
            if client_key in SAME:
                require(raw==checked_bytes(binary,original[client_key]),'different linked arithmetic leaf '+k)
    marks=read_json(MARKERS)
    archive=read_json(TRANSCRIPT)
    require(archive['candidate_elf_sha256']==sha(images['original']),'different original transcript image')
    statements={}
    expected=set(LEAVES)-{'CANDIDATE_MUSL_MEMCPY'}|{'POLY1305_FULL_BLOCK_MAC'}
    require(set(marks)==expected,'incorrect extracted kernel set')
    for name,term in marks.items():
        digest=sha(term.encode())
        require(term.startswith('|- forall ') and digest==archive['all_statements_sha256'][name], 'unrecognized kernel statement '+name)
        if name in LEAVES:
            require(term.count('ensures arm')==1 and term.startswith('|- forall pc '),'arithmetic leaf is not PC-parametric')
        statements[name]=digest
    name='CANDIDATE_MUSL_MEMCPY'
    cp=full_log(HERE/'snow-open-complete-kernel.log.gz')
    term=cp.split('ZDR_THEOREM '+name+'\n')[1].split('\nZDR_END_THEOREM '+name+'\n')[0]
    require(sha(term.encode())==copy['common_results']['statements_sha256'][name] and term.startswith('|- forall pc '),'musl leaf changed')
    statements[name]=sha(term.encode())
    client_log=full_log(HERE/'client-open-kernel.log.gz')
    for name in ('CLIENT_SNOW_DECRYPT_KEY_DERIVATION','CLIENT_AEAD_VERIFY_AND_ROUTE'):
        term=client_log.split('BEGIN '+name+'\n')[1].split('\nEND '+name+'\n')[0]
        require(sha(term.encode())==trusted['theorem_statement_sha256'][name] and term.count('ensures arm')==1,'changed client arithmetic')
        statements[name]=sha(term.encode())
    require(int(symbols['poly_proc']['pc'],16)==int(symbols['poly_block']['pc'],16)+348,'wrong tail-call displacement')
    for name,(symbol,pc) in LEAVES.items():require(int(symbols[symbol]['pc'],16)==pc,'unbound '+name)
    return symbols,statements


def controls(image):
    result={}
    for name,pc,old,new,f,arg,diagnostic in MUTATIONS:
        off=file_offset(image,pc)
        require(image[off:off+4].hex()==old,'changed mutation site '+name)
        changed=image[:off]+bytes.fromhex(new)+image[off+4:]
        try:f(changed,arg)
        except ValueError as err:
            if diagnostic not in str(err):raise ValueError(f'wrong failure in {name}: {err}') from err
        else:raise ValueError('accepted '+name)
        result[name]={'pc':hex(pc),'diagnostic':diagnostic}
    return result


def run(client,original,framed,clang,lld,qemu):
    images={k:p.read_bytes() for k,p in [('client',client),('original',original),('framed',framed)]}
    symbols,statements=bind(images)
    binary=images['client']
    traces={'public/'+k:route(binary,v) for k,v in [('tag_match',True),('tag_difference',False)]}
    for f,label in ((entry,'empty_ad_entry'),(block,'full_block_induction')):
        for flag in (True,False):traces[f'poly/{label}/{int(flag)}']=f(binary,flag)
    traces.update({f'poly/tail/{r}':mac_tail(binary,r) for r in range(16)})
    traces['chacha/zero_bulk']=zero_bulk(binary)
    traces.update({f'chacha/tail/{r}':stream_tail(binary,r) for r in range(64)})
    rejected=controls(binary)
    with tempfile.TemporaryDirectory() as tmp:executed=vectors(client,Path(tmp),clang,lld,qemu,CLIENT)
    inputs={TRANSCRIPT,PRIOR,COPY,CALLER,MARKERS,HERE/'snow-open-complete-kernel.log.gz',HERE/'client-open-kernel.log.gz',
        HERE/'client_response_open_fixture.S',HERE/'client-second-layout.json',Path(__file__).resolve(),
        ROOT/'experiments/static-sha256/chacha_native_bulk.ml',ROOT/'experiments/static-sha256/poly1305_blocks.ml'}
    inputs.update(Path(m.__file__).resolve() for m in list(sys.modules.values()) if getattr(m,'__file__',None)
                  and Path(m.__file__).suffix=='.py' and Path(m.__file__).resolve().is_relative_to(ROOT))
    return {'client_elf_sha256':CLIENT,'service_elf_sha256':{p:sha(images[p]) for p in ('original','framed')},
            'call':{'from_complete_frame':'0x3842d8','open':'0x5137d0','return':'0x3857a0','receive_key_in_awaiting':40,
                    'nonce':0,'ad_bytes':0,'tag_bytes':16,'payload_counter':1,'wire_range':[26,61466],'payload_range':[10,61450]},
            'composition':'HOL Light leaf theorems and client ARM64 symbolic execution',
            'symbols':symbols,'hol_statement_sha256':statements,
            'trace':traces,'controls':rejected,'executed':executed,
            'input_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sorted(inputs)},
            'tool_sha256':{n:sha(p.read_bytes()) for n,p in [('clang',clang),('lld',lld),('qemu',qemu)]},
            'triton':version('triton-library'),'capstone':version('capstone'),
            'scope':'Fresh established response, same-image cipher object/vtable, disjoint writable buffers and aligned live stack. Numerical tag and successful output follow by composing the exact Poly1305 and ChaCha20 leaf postconditions at the validated call sites. No new single HOL entry-to-return theorem. The receive key relationship across peers, frame delivery and scheduling require separate premises.'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('client','original','framed'):p.add_argument(arg,type=Path)
    for arg in ('clang','lld','qemu'):p.add_argument('--'+arg,type=Path,required=True)
    print(json.dumps(run(**vars(p.parse_args())),indent=2,sort_keys=True))
