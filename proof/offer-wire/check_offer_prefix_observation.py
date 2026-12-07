#!/usr/bin/env python3
"""Replay the strict offer-prefix proof and its archived public transfer partitions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ARTICLE=HERE/'offer_prefix_observation.rs'
VECTORS=HERE/'offer_prefix_observation_vectors.rs'
ARCHIVE=HERE/'evidence.json'
PIN='8867af9fc80e74b510560b619b8ae47acc01f97368736050778907dbbba56aa7'
DOC=ROOT/'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'
TOOLS={'verus':'c2ba0b04a0195bb76c25e340f3bc3eb5691a268056a733965d2fdf107a89d4d0',
       'rust_verify':'4d22df9aa997a7b39990468ab66dbf2cc236a0dba87b1e7b3ca1bb11052296c2',
       'vstd.vir':'7891f549b26c095e49ec885d9941453c05d0bf26e495756fe7f7540a89faa56e',
       'z3':'e583c4186a45e72411fa2cb2048401eed03f0f8e5f24694676a8f6271a50b765'}
def digest(data):return hashlib.sha256(data).hexdigest()
def sha(path):return digest(path.read_bytes())
def check(path,want):
    if sha(path)!=want:raise ValueError(f'different input {path}')

def archive():
    check(ARCHIVE,PIN)
    d=json.loads(ARCHIVE.read_text());shared=d['shared_result'];paired=shared['paired_socket_run']
    for name,h in d['source_sha256'].items():check(ROOT/name,h)
    for name,h in shared['upstream_sha256'].items():check(ROOT/'proof'/name,h)
    for name,rec in d['profiles'].items():
        cli=shared|{'profile':name,'service_sha256':rec['service_sha256']}
        if digest((json.dumps(cli,sort_keys=True,indent=2)+'\n').encode())!=rec['complete_cli_sha256']:
            raise ValueError('inconsistent native profile archive '+name)
    if set(d['profiles'])!={'original','framed'}:raise ValueError('missing required service profile')
    for who in ('send','receive'):
        for segment in ('prefix','body'):
            for what in ('progress','zero','interrupted','error'):
                rec=shared['transport'][who][segment][what]
                if min(rec['unsat_batches'][solver] for solver in ('Bitwuzla','Z3'))<=0:raise ValueError('missing native transfer fact')
    check(DOC,paired['document_sha256']);doc=DOC.read_bytes()
    key=hashlib.sha256(b'wire public bytes').digest()
    limits=struct.pack('>II',16392,61440)
    conf=b'confined-tee/config/v1\x00one-request\x00no-resume\x00no-early-data\x00Noise_NK_25519_ChaChaPoly_SHA256'
    deployment=b''.join(hashlib.sha256(bytes([i])).digest() for i in range(3))+hashlib.sha256(conf+limits).digest()
    body=b'ZTO1'+key+deployment+limits+struct.pack('>I',len(doc))+doc
    frame=struct.pack('>I',len(body))+body
    if (digest(frame)!=paired['frame_sha256'] or len(frame)!=paired['framed_bytes']
            or frame[180:]!=doc or any(min(paired[name])<=0 or sum(paired[name])!=len(frame)
                                        for name in ('send_counts','receive_counts'))):
        raise ValueError('historical public frame differs')
    return d,frame

def run(cmd,w,okay=True):
    r=subprocess.run(cmd,cwd=w,capture_output=True,text=True,timeout=1800)
    output=r.stdout+r.stderr
    if okay and r.returncode:raise ValueError(f'command failed ({r.returncode})\n'+output)
    return r.returncode,output

def strict(cmd,w):
    _,out=run(cmd,w);m=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',out,re.M)
    if not m or 'partial verification' in out:raise ValueError('incomplete strict verification\n'+out)
    return int(m[1])

def common(v):return [v,'--crate-type','lib','--num-threads','1','--rlimit','80','--triggers-mode','silent']
def flags(w,v):
    return [*common(v),'--crate-name','offer_prefix_observation','--import',f'confined_boundary={w}/boundary.vir',
            '--extern',f'confined_boundary={w}/libconfined_boundary.rlib']

CASES=(
    ('encode','omit_first_document_byte','let ok=offer::encode(&mut body,offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc})',
        'let ok=offer::encode(&mut body,offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:&doc[1..]})'),
    ('sender','emit_only_magic','effects::write_frame(io,&body,','effects::write_frame(io,&body[..4],'),
    ('step','relay_borrows_future_bytes','Lane::Relay=>s.sent,Lane::Receive=>s.arrived','Lane::Relay=>w,Lane::Receive=>s.arrived'),
    ('step','receiver_bypasses_relay','Lane::Send=>w,Lane::Relay=>s.sent,Lane::Receive=>s.arrived','Lane::Send=>w,Lane::Relay=>s.sent,Lane::Receive=>s.sent'),
    ('phase','combine_header_and_body_in_one_native_call','l!=Lane::Relay && i<4','false && i<4'),
    ('interrupted','retry_closes_writer','Act::Interrupted(_)=>s,','Act::Interrupted(_)=>Flow{send_closed:true,..s},'),
    ('visible','count_doc_one_byte_early','else{(n-180) as nat}','else{(n-179) as nat}'),
    ('read_once','repeat_first_octets','copy_from_slice(&self.data[old_pos..end])','copy_from_slice(&self.data[..n])'),
    ('capture','silently_increase_relay_reach','let end=if reach<=writer.sent.len(){reach}else{writer.sent.len()};','let end=writer.sent.len();'),
    ('capture','claim_all_arrivals_consumed','reached:end,consumed:count,write,read','reached:end,consumed:end,write,read'),
)
def controls(w,v,path):
    original=path.read_text();out={}
    for target,name,old,new in CASES:
        if original.count(old)!=1:raise ValueError('ambiguous mutation '+name)
        path.write_text(original.replace(old,new))
        try: rc,log=run([*flags(w,v),'--verify-root','--verify-function','*'+target,path],w,False)
        finally:path.write_text(original)
        failure=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied[^\n]*)$',log,re.M)
        if (not rc or not failure or path.name+':' not in log
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I)):
            raise ValueError('unexpected mutation '+name+'\n'+log[-2300:])
        out[name]=failure[1]
    return out

def fixture(w,v,d,frame):
    data=w/'archived-offer.frame';data.write_bytes(frame);paired=d['shared_result']['paired_socket_run']
    with tempfile.TemporaryDirectory(dir=os.getenv('ZDR_EXEC_TMP','/tmp'),prefix='zdr-offer-ordinary-') as tmp:
        exe=Path(tmp)/'fixture'
        run(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}',
             '-L',f'dependency={v.parent}','--extern',f'offer_prefix_observation={w}/liboffer_prefix_observation.rlib',
             VECTORS,'-o',exe],w)
        _,out=run([exe,data,DOC,*[','.join(map(str,paired[n])) for n in ('send_counts','receive_counts')]],w)
    cuts=[[4575,4569,4559],[325,180,175],[181,180,179],[3,2,1],[4576,400,181]]
    want=['cut '+' '.join(map(str,[s,a,c,max(0,c-180)])) for s,a,c in cuts]
    total=3*(len(frame)+1)+len(cuts)+1
    if out.splitlines()!=want+[f'all {len(frame)} {len(frame)-180} {total}']:
        raise ValueError('different public prefix replay\n'+out)
    return {'document_sha256':paired['document_sha256'],'frame_sha256':paired['frame_sha256'],
            'frame_bytes':len(frame),'document_bytes':len(frame)-180,'archived_sends':paired['send_counts'],
            'archived_reads':paired['receive_counts'],'source_software_scenarios':total+1,
            'every_cut_per_lane':len(frame)+1,'examples_sent_reached_consumed':cuts,'client_sha256':d['shared_result']['client_sha256'],
            'profiles':d['profiles']}

def after(w,v,boundary):
    for name,h in TOOLS.items():check(v.parent/name,h)
    d,frame=archive();path=w/ARTICLE.name;shutil.copyfile(ARTICLE,path)
    n=strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,path],w)
    live=fixture(w,v,d,frame);negative=controls(w,v,path)
    source=ROOT/'tee/boundary/src'
    return {'parents_sha256':{str(ARCHIVE.relative_to(ROOT)):PIN},'selected_tools_sha256':TOOLS,
            'inputs_sha256':{str(x.relative_to(ROOT)):sha(x) for x in (Path(__file__).resolve(),ARTICLE,VECTORS,DOC,*sorted(source.rglob('*.rs')))},
            'strict_stock_boundary':boundary,'strict_offer_prefix_observation':n,'public_fixture':live,'semantic_controls':negative}

def verify(w,v):
    n=strict([*common(v),'--crate-name','confined_boundary','--no-cheating','--compile','--export',w/'boundary.vir',
              '--out-dir',w,ROOT/'tee/boundary/src/lib.rs'],w)
    return after(w,v,n)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or specify --verus')
    with tempfile.TemporaryDirectory(prefix='zdr-offer-prefix-') as tmp:report=verify(Path(tmp),args.verus.resolve())
    print(json.dumps(report,indent=2,sort_keys=True))
