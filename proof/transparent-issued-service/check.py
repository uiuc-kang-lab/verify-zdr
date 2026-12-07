"""Strictly verify the transparent, issued ordinary service and its public control interface."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ISSUED = 'proof/issued-responder-flight/evidence.json'
DUMMY = 'proof/issued-responder-application/evidence.json'
RECEIPT = 'proof/forwarded-offer-receipt/evidence.json'
HANDLER = 'proof/relayed-handler-output/evidence.json'
PARENTS = {
    ISSUED:'16bbb4ec2ad9ea6a09304750da040f9c53c86f309eef48837571c1fb480c0bcf',
    DUMMY:'758e837cf1c6fc781424ecd9509e02a8eaa5d4fb8f892c146b6f2b64fafbf30f',
    RECEIPT:'9e0d0e41342e6fe3bfa5d2d53665ca678f991b48cf99a4a93846635b2cd326fb',
    HANDLER:'b60fbd20cf5149ed14ef3cd9b7fcd9e44e883b2b4bbf5683c2245b004e87d055',
}
SPEC = 'assurance/security-experiment.md'
SPEC_SHA = '33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(text, old, new):
    if text.count(old)!=1:raise ValueError('changed source site '+old[:100])
    return text.replace(old,new)


def stage(root,work,verus):
    for name,pin in {**PARENTS,SPEC:SPEC_SHA}.items():
        if sha(root/name)!=pin:raise ValueError('changed pinned parent '+name)
    spec=importlib.util.spec_from_file_location('transparent_issued_flight',(root/ISSUED).with_name('check.py'))
    flight=importlib.util.module_from_spec(spec);spec.loader.exec_module(flight)
    entry,_=flight.stage(root,work,verus)
    parent=json.loads((root/ISSUED).read_bytes())
    src=entry.parent
    if {p.name:sha(p) for p in src.glob('*.rs')}!=parent['staged_sha256']:
        raise ValueError('issued responder stage changed')
    server=src/'server.rs'
    server.write_text(server.read_text()+'''
verus! {
pub proof fn issued_limits<P:Primitives>(s:Started<P::Handshake>,nonce:&[u8;32],
    dep:&[[u8;32];4],req:u32,rsp:u32)
    requires bound::<P>(s,nonce,dep,req,rsp),
    ensures s.request_limit()==req,s.response_limit()==rsp,
{}
}
''')
    bridge=src/'bridge.rs'
    bridge.write_text(bridge.read_text()+'\n'+(HERE/'port.rs').read_text()+'\n')
    shutil.copyfile(HERE/'driver.rs',src/'transparent_driver.rs')
    entry.write_text(entry.read_text()+'\npub mod transparent_driver;\n')
    predecessor=json.loads((root/RECEIPT).read_bytes())
    for dst,source in {'forward_bank':'proof/forwarded-offer-receipt/bank.rs',
                       'forwarded_receipt':'proof/forwarded-offer-receipt/receipt.rs',
                       'packet_events':'proof/packet-authentication-origin/events.rs'}.items():
        if sha(root/source)!=predecessor['staged_sha256'][dst+'.rs']:raise ValueError('changed stopped game projection')
        shutil.copyfile(root/source,src/(dst+'.rs'))
    shutil.copyfile(HERE/'origin.rs',src/'transparent_origin.rs')
    entry.write_text(entry.read_text()+'\npub mod transparent_origin; pub mod packet_events; pub mod forwarded_receipt; pub mod forward_bank;\n')
    return entry,parent


def invoke(v,entry,work,args):
    p=subprocess.run([v,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1',
                      '--triggers-mode','silent','--rlimit','50','--out-dir',work,*args,entry],cwd=work,
                      text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1200,
                      env=os.environ|{'RUST_MIN_STACK':'67108864'})
    return p.returncode,p.stdout

CONTROLS={
    'route_foreign_owner_into_service':('bridge','poll','if address!=s.id','if false'),
    'continue_after_public_stop':('bridge','poll','if stop {return Poll::Stopped','if false {return Poll::Stopped'),
    'issue_for_different_challenge':('bridge','offer','state.provider,Route{id,to_service:false},&nonce',
            'state.provider,Route{id,to_service:false},&[0u8;32]'),
    'replace_first_at_protected_endpoint':('bridge','first','o.server.finish(&first,&mut second)','o.server.finish(&[0u8;48],&mut second)'),
    'discard_real_response_before_receipt':('bridge','application','keep.extend_from_slice(ct);','keep.extend_from_slice(&[]);'),
    'digest_an_empty_response':('bridge','receipt','N::sha256(state.cipher.as_slice())','N::sha256(&[])'),
    'request_scheduling_choice_at_wrong_phase':('transparent_driver','select','policy.next(id,stage)','policy.next(id,Stage::Challenge)'),
    'swap_responder_send_split_key':('transparent_origin','actual_operation','t2:t.send_key()','t2:t.receive_key()'),
}


def reject(entry,w,v):
    out={}
    for name,(module,fn,old,new) in CONTROLS.items():
        path=entry.with_name(module+'.rs');source=path.read_text()
        path.write_text(once(source,old,new))
        try:rc,log=invoke(v,entry,w,['--verify-only-module',module,'--verify-function','*'+fn])
        finally:path.write_text(source)
        if (not rc or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',log,re.M)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or re.search(r'error\[E|resource limit|timed out|internal error',log,re.I)):
            raise ValueError(name+' failed to reject its logical claim: '+log)
        out[name]=module+'::'+fn
        print('rejected '+name,file=sys.stderr,flush=True)
    return out


def privacy(work,v,rustc):
    pre='extern crate confined_boundary as b; use b::{bridge::{Local,Grant,Closed},composition::Handler,effects::Io};\n'
    cases={
        'read_hidden_network_object':('fn leak<S,I:Io,H:Handler>(p:Local<S,I,H>){let _=p.io;}','E0616','io'),
        'read_retained_stage':('fn leak<S,I:Io,H:Handler>(p:Local<S,I,H>){let _=p.state;}','E0616','state'),
        'extract_protected_handler':('fn leak<I:Io,H:Handler>(p:Closed<I,H>){let _=p.handler;}','E0616','handler'),
        'unpack_grant':('fn leak<S,I:Io,H:Handler>(p:Grant<S,I,H>){let _=p.local;}','E0616','local'),
        'reuse_consumed_stage':('fn twice<S,I:Io,H:Handler>(p:Local<S,I,H>){let _=b::bridge::poll(p,1,true);let _=b::bridge::poll(p,1,false);}','E0382','moved'),
    }
    path=work/'caller.rs'
    args=[rustc,'--edition=2021','--crate-type=lib','--extern',f'confined_boundary={work}/libconfined_boundary.rlib',
          '--extern',f'vstd={v.parent}/libvstd.rlib','-L',f'dependency={v.parent}','-L',f'dependency={work}',path]
    def build(body):
        path.write_text(pre+body);p=subprocess.run(args,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        return p.returncode,p.stdout
    rc,log=build('fn close<S,I:Io,H:Handler>(p:Local<S,I,H>){let id=p.locator();drop(b::bridge::poll(p,id,true));}')
    if rc:raise ValueError(log)
    for name,(body,code,needle) in cases.items():
        rc,log=build(body)
        if not rc or 'error['+code+']' not in log or needle not in log:raise ValueError(name+': '+log)
    return {name:code for name,(_,code,_) in cases.items()}


SCOPE=dict(entry='transparent_driver::run',protected_entry='bridge::enroll; bridge::offer; bridge::first; bridge::application; bridge::receipt',
    stages=['challenge','first','request','receipt'],maximum_public_decisions=4,
    actual_issuer='the provisioned Provider and its authorized issuance trace on the read challenge and generated responder',
    same_address_io=True,foreign_action_consumes_port=False,stop_reads_or_writes_more=False,
    first='original Started::finish on exactly the received 48-byte payload, no local client token',
    server='original composition::serve on the returned channel and retained protected Handler',
    result='authenticated original request and actual handler-selected record, sealed on T2 at nonce zero with empty AD',
    public_receipt='32 bytes of SHA-256 over flushed response ciphertext, outside the four-byte response length',
    public_policy_inputs=['owner','returned phase'], public_test_private_inputs=False,
    independent_approval='same approved offer, challenge, first flight and binding; the service performs no client approval',
    local_sender='all 13 receipt-game sender fields derived from the protected response and handshake',
    occurrence_premises=['faithful stopped event export and actual post-cut sender index','same receipt-side split keys and responder flight',
                         'honest empty handshake payloads and same successful response opening'],
    client_cancellation='cooperative sampling at phase returns or underlying I/O refusal; no asynchronous rollback',
    physical_responder_granted_by_v1=False, authorized_private_handler_in_ideal_proved=False,
    deployment_workload_probability=None,native_hardware_attestations=0)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=HERE.parents[1]);ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=ap.parse_args();v=a.verus.resolve();root=a.root.resolve()
    with tempfile.TemporaryDirectory(prefix='zdr-transparent-') as tmp:
        w=Path(tmp);entry,parent=stage(root,w,v)
        checks=reject(entry,w,v)
        rc,log=invoke(v,entry,w,['--no-cheating','--compile'])
        match=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
        if rc or not match or 'partial verification' in log:raise ValueError(log)
        n=int(match[1]);print(f'whole production boundary: {n} verified',file=sys.stderr,flush=True)
        rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
        if sha(rustc)!=parent['rustc_sha256']:raise ValueError('changed Rust compiler')
        from runtime import build,INPUTS
        outcomes=build(root,w/'fixture',w/'libconfined_boundary.rlib',v)
        compiler=privacy(w,v,rustc)
        local={f'proof/transparent-issued-service/{p.name}':sha(p) for p in sorted(HERE.iterdir()) if p.suffix in {'.rs','.py','.md'}}
        res=dict(schema='transparent-issued-service-v1',parents_sha256=PARENTS,scope=SCOPE,images=parent['images'],
            inputs_sha256={**local,**{p:sha(root/p) for p in INPUTS},SPEC:SPEC_SHA},
            tools_sha256=parent['tools_sha256'],rustc_sha256=sha(rustc),production_tree_sha256=parent['source_tree_sha256'],
            staged_sha256={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
            strict_no_cheating=n,semantic_controls=checks,rust_visibility_controls=compiler,ordinary=outcomes)
        print(json.dumps(res,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
