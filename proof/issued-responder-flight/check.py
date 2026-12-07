"""Check the source join from restricted measured issuance to the addressed second flight."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ISSUED = 'proof/fresh-issuer-responder/evidence.json'
FLIGHT = 'proof/causal-tcp-flight/evidence.json'
PARENTS = {ISSUED: 'e263c15fe6a189e6685ce866e1e2c13501e4717f737e64c8214c90b650940c8b',
           FLIGHT: '0f188aa017166c886dce27e6a8ce48f65fd1e9137e8108cbc95accc96b54f418'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def interval(text, left, right):
    if text.count(left) != 1 or text.count(right) != 1:
        raise ValueError('ambiguous pinned source interval')
    return text[text.index(left):text.index(right)]


def stage(root, w, verus):
    for path, wanted in PARENTS.items():
        if sha(root/path) != wanted:
            raise ValueError('changed parent '+path)
        parent = json.loads((root/path).read_bytes())
        for name, pin in parent['inputs_sha256'].items():
            if sha(root/name) != pin:
                raise ValueError('changed pinned source '+name)
    prior = json.loads((root/ISSUED).read_bytes())
    tree = {str(p.relative_to(root)):sha(p) for p in sorted((root/'tee/boundary/src').rglob('*.rs'))}
    if hashlib.sha256(json.dumps(tree, sort_keys=True,separators=(',', ':')).encode()).hexdigest()!=prior['production_boundary_tree_sha256']:
        raise ValueError('production boundary tree changed')
    for name, pin in prior['tools_sha256'].items():
        if sha(verus.parent/name) != pin:
            raise ValueError('changed verifier '+name)
    issued = load((root/ISSUED).with_name('check.py'), 'issued_responder_parent')
    entry = issued.stage(root, w)
    flight = load((root/FLIGHT).with_name('participant_build.py'), 'causal_stream_parent')
    source = w/'flight'
    source.mkdir()
    flight.stage(root,source,verus)
    src = entry.parent
    # These two standard array-fill instances also appear in the joined #326
    # client proof. They retain the existing compiler-erased array assertions.
    attestation = src/'attestation_path.rs'
    content = attestation.read_text()
    for anchor, replacement in (
        ('proof {assert(state.seen@ =~=',
         'proof {vstd::array::axiom_spec_array_fill_for_copy_type::<bool,5>(false); assert(state.seen@ =~='),
        ('let mut out=[0u8;48];let mut i=0usize;',
         'let mut out=[0u8;48];let mut i=0usize; proof {vstd::array::axiom_spec_array_fill_for_copy_type::<u8,48>(0u8);}'),
    ):
        if content.count(anchor)!=1:
            raise ValueError('changed array-fill proof site')
        content=content.replace(anchor,replacement)
    attestation.write_text(content)
    with (src/'server.rs').open('a') as server:
        server.write((HERE/'encoded.rs').read_text())
    with (src/'client.rs').open('a') as client:
        client.write((HERE/'accepted.rs').read_text())
    (src/'observer.rs').write_bytes((source/'observer.rs').read_bytes())
    gen = (source/'this_generate.rs').read_text()
    impl = interval(gen,'pub struct Flight {','pub proof fn denotation')
    construct = """
pub(crate) fn from_reply(second:&[u8;48],route:Route) -> (f:Flight)
    ensures f.bytes()==crate::offer::word_bytes(48)+second@, f.sent()==0, f.owner()==route,
{
    let mut wire=[0u8;52];
    crate::offer::write_word(&mut wire,0,48);
    wire[4..].copy_from_slice(second);
    assert(wire@ =~= crate::offer::word_bytes(48)+second@);
    Flight {wire, used:0, route}
}
"""
    (src/'generated_flight.rs').write_text('use vstd::prelude::*; use alloc::vec::Vec; use crate::observer::Route;\nverus! {\n'+impl+construct+'\n}\n')
    participant = (source/'participant.rs').read_text()
    types = interval(participant,'pub struct Stream {','pub fn accept<')
    methods = participant[participant.index('impl Stream {'):].removesuffix('}\n}\n')
    adapter = """
pub(crate) fn returned(second:&[u8;48],owner:Route) -> (s:Stream)
    ensures s.owner()==owner,s.wire()==crate::offer::word_bytes(48)+second@,s.at()==0,!s.halted(),
{ Stream{flight:crate::generated_flight::from_reply(second,owner),stopped:false} }
impl Stream {
    pub(crate) fn address(&self) -> (r:Route) ensures r==self.owner() { self.flight.address() }
}
"""
    (src/'causal_participant.rs').write_text('use vstd::prelude::*; use alloc::vec::Vec; use crate::{generated_flight::Flight,observer::Route};\nverus! {\n'+types+methods+adapter+'\n}\n')
    entry.write_text(entry.read_text()+'\npub mod observer; mod generated_flight; pub mod causal_participant; pub mod bridge;\n')
    (src/'bridge.rs').write_bytes((HERE/'bridge.rs').read_bytes())
    return entry, issued


def flags(v):
    return [str(v),'--crate-type=lib','--crate-name','confined_boundary','--num-threads','1','--triggers-mode','silent','--rlimit','45']


def run(args, where):
    p = subprocess.run(args,cwd=where,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,
                       env=os.environ|{'RUST_MIN_STACK':'67108864'},timeout=1200)
    return p.returncode,p.stdout



# Each mutation changes a decision or a value in executed code. The checker
# accepts only a failed proof obligation localized to the named function.
MUTATIONS = {
    'foreign_issuer_context': ('issue', 'owner.id != backend.configuration.context', 'false'),
    'substitute_received_offer': ('approve', '|| !policy::same_bytes(received_offer,&opened.offer)', '|| false'),
    'grant_for_wrong_client_draw': ('approve', '!crate::same_digest(nonce,&opened.nonce)', 'false'),
    'admit_bad_frame_length_word': ('receive', 'offer::read_word(first,0)!=48', 'offer::read_word(first,0)!=47'),
    'substitute_public_second': ('receive', '::returned(&second,route)', '::returned(&[0u8;48],route)'),
    'wrong_owner_read': ('take', 'route.id!=owner.id || route.to_service!=owner.to_service', 'route.to_service!=owner.to_service'),
    'stop_the_other_owner': ('stop_waiting', 'self.left.take().is_some()', 'self.right.take().is_some()'),
    'allow_duplicate_owner': ('enroll', 'if left.id == right.id', 'if false'),
}


def rejected(entry,work,v):
    path=entry.parent/'bridge.rs'
    original=path.read_text()
    results={}
    try:
        for name,(function,before,after) in MUTATIONS.items():
            match=re.search(r'pub(?:\(crate\))? fn '+function+r'(?:<|\()',original)
            later=original[match.end():]
            end=re.search(r'\n\s*pub (?:open spec |closed spec )?fn ',later)
            right=match.end()+end.start() if end else len(original)
            body=original[match.start():right]
            if body.count(before)!=1:
                raise ValueError('changed mutation '+name)
            path.write_text(original[:match.start()]+body.replace(before,after)+original[right:])
            args=[*flags(v),'--verify-only-module','bridge','--verify-function','*'+function,entry]
            rc,log=run(args,work)
            lines=[int(n) for n in re.findall(r'bridge\.rs:(\d+):',log)]
            first=original.count('\n',0,match.start())+1
            last=original.count('\n',0,right)+1
            if (rc==0 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',log,re.M)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or not any(first<=n<=last for n in lines)
                or re.search(r'error\[E|resource limit|timed out|internal error',log,re.I)):
                raise ValueError(name+' failed to isolate its proof obligation: '+log[-3500:])
            results[name]='bridge::'+function
            print('rejected '+name,file=sys.stderr,flush=True)
    finally:
        path.write_text(original)
    return results


def privacy(work, verus, rustc):
    prefix='extern crate confined_boundary as b; use b::{bridge::{Handle,Reply},noise_nk::Primitives};\n'
    signatures={
        'static_from_approved_handle': ('fn read<P:Primitives>(h:Handle<P>){let _=h.server;}','E0616','server'),
        'secret_transport_from_reply': ('fn read<P:Primitives>(r:Reply<P>){let _=r.transport;}','E0616','transport'),
        'bypass_pair_enrollment': ('fn loose<P:Primitives>(h:Handle<P>,r:b::observer::Route,x:&[u8]){let _=b::bridge::receive(&mut Some(h),r,x);}','E0603','private'),
        'reuse_moved_approval': ('fn split<P:Primitives>(h:Handle<P>){let _twice=(h,h);}','E0382','moved value'),
    }
    args=[rustc,'--edition=2021','--crate-type=lib','--extern',f'confined_boundary={work}/libconfined_boundary.rlib',
          '--extern',f'vstd={verus.parent}/libvstd.rlib','-L',f'dependency={work}','-L',f'dependency={verus.parent}']
    probe=work/'client_probe.rs'
    probe.write_text(prefix+'fn dispose<P:Primitives>(h:Handle<P>,r:Reply<P>){drop((h,r));}')
    rc,log=run([*args,probe],work)
    if rc: raise ValueError(log)
    out={}
    for key,(body,code,needle) in signatures.items():
        probe.write_text(prefix+body)
        rc,log=run([*args,probe],work)
        if rc==0 or 'error['+code+']' not in log or needle not in log:
            raise ValueError(key+' failed for an unexpected reason: '+log)
        out[key]=code
    return out


SCOPE = dict(
    issuer='server::start_observed on Provider<noise::Noise> with provisioned owner and received challenge',
    approval='client::approve on nitro_client::Attested and the same encoded offer and client draw',
    first='original server::Started::finish on the already-issued noise_nk::Handshake',
    stream='causal_participant::Stream::take and stop with the returned channel transcript',
    client_completion='client::Accepted::finish on the actually received complete frame',
    addressed_owners=2, duplicate_owner_enrollment=False,
    wrong_route_consumes_waiting_slot=False, pre_first_stop_consumes_only_named_handle=True,
    scheduler_receives_static_secret=False, scheduler_receives_ephemeral_coin=False,
    new_native_attestation_measurements=0, more_v1_issuer_access=False,
    deployment_issuance_law=None, native_io_correspondence_required=True,
)


def qualify(root,entry,w,v,rustc,n,controls,compiler):
    previous=json.loads((root/ISSUED).read_bytes())
    flight=json.loads((root/FLIGHT).read_bytes())
    if sha(rustc)!=previous['rustc_sha256']:
        raise ValueError('different rustc')
    local={f'proof/issued-responder-flight/{name}':sha(HERE/name) for name in
           ('README.md','bridge.rs','encoded.rs','accepted.rs','check.py')}
    return dict(schema='issued-responder-flight-v1',parents_sha256=PARENTS,inputs_sha256=local,
                source_tree_sha256=previous['production_boundary_tree_sha256'],images=flight['images'],
                tools_sha256=previous['tools_sha256'],rustc_sha256=sha(rustc),strict_no_cheating=n,
                staged_sha256={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
                semantic_controls=controls,rust_visibility_controls=compiler,scope=SCOPE)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=HERE.parents[1])
    ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required=not os.environ.get('ZDR_VERUS'))
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='issued-flight-') as tmp:
        w=Path(tmp);v=args.verus.resolve();entry,prior=stage(args.root.resolve(),w,v)
        rc,log=run([*flags(v),'--no-cheating','--compile','--out-dir',w,entry],w)
        result=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
        if rc or not result or 'partial verification' in log:
            raise ValueError(log)
        n=int(result[1])
        print(f'full strict production join: {n}',file=sys.stderr,flush=True)
        rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
        controls=rejected(entry,w,v)
        compiler=privacy(w,v,rustc)
        print(json.dumps(qualify(args.root.resolve(),entry,w,v,rustc,n,controls,compiler),sort_keys=True,indent=2))
if __name__=='__main__':
    main()
