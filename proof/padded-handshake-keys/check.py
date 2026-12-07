"""Replay the approved and issued NK endpoints with their actual derived slots."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
B=ROOT/'tee/boundary/src'


def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()


def change(s,a,b):
    if s.count(a)!=1: raise ValueError(a)
    return s.replace(a,b)


def check(exports,work):
    files=[HERE/'check.py',HERE/'slots.in',HERE/'projections.in',HERE/'join.rs',HERE/'adapter.rs',B/'noise_nk.rs',B/'handshake.rs',ROOT/'tee/src/channel.rs',ROOT/'tee/src/noise.rs']
    for name in ('padded-issued-session','padded-approved-session','duplex-traffic-keys'):
        receipt=PROOF/name/'evidence.json'
        files.append(receipt)
        if name!='duplex-traffic-keys':
            for f,h in json.loads(receipt.read_bytes())['inputs_sha256'].items():
                if sha(ROOT/f)!=h:raise ValueError(f)
    parent=PROOF/'padded-packet-submission/evidence.json'
    cert=json.loads(parent.read_bytes())
    tool=Path(os.environ['ZDR_VERUS']).resolve()
    for root,pins in ((exports,cert['confined_boundary_exports']),(tool.parent,cert['tools_sha256'])):
        if any(sha(root/f)!=h for f,h in pins.items()):raise ValueError(root)
    native=(ROOT/'tee/src/channel.rs').read_text()
    noise=(ROOT/'tee/src/noise.rs').read_text()
    if native.count('self.primitives.as_mut()?.keypair()')!=1 or noise.count('noise_nk::generate_keypair(self)')!=1:
        raise ValueError('native key generation changed')
    body='Some(noise_nk::Handshake::responder(self.primitives.take()?, private, binding))'
    if native.count(body)!=1 or (HERE/'adapter.rs').read_text().count(body)!=1:
        raise ValueError('native responder changed')
    files.append(parent)
    pins={str(p.relative_to(ROOT)):sha(p) for p in files}
    spec=importlib.util.spec_from_file_location('endpoint_stage',PROOF/'padded-approved-session/stage.py')
    st=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(st)
    lib=st.stage(work,client_extension=PROOF/'padded-approved-session/approved.rs',extra_modules=[PROOF/'padded-issued-session/issued.rs',HERE/'join.rs',HERE/'adapter.rs'])
    text=lib.read_text().replace('same_digest,handshake,composition','same_digest,composition')
    lib.write_text(text+'pub mod handshake; pub mod noise_nk; pub use confined_boundary::freshness;\n')
    for name in ('client','issued','operations','receipt'):
        p=lib.with_name(name+'.rs')
        s=p.read_text().replace('use confined_boundary::noise_nk::','use crate::noise_nk::').replace('use confined_boundary::{noise_nk::{Channel,Primitives},','use crate::noise_nk::{Channel,Primitives};\nuse confined_boundary::{').replace('composition::Transport,handshake::Endpoint,','composition::Transport,')
        if name=='issued':s=s.replace('use vstd::prelude::*;','use crate::handshake::{Endpoint,Crypto};\nuse vstd::prelude::*;')
        if name=='receipt':s=s.replace('effects::{self,Hash,Io},noise_nk::{Channel,Primitives}', 'effects::{self,Hash,Io}').replace('use crate::operations', 'use crate::noise_nk::{Channel,Primitives};\nuse crate::operations')
        p.write_text(s)
    p=lib.with_name('handshake.rs')
    s=(B/'handshake.rs').read_text()
    s=s[:s.index('verus! {')]+'pub use confined_boundary::handshake::{Session,Endpoint};\nverus! {\n'+s[s.index('pub trait Crypto'): ]
    s=change(s,'    spec fn accepts(', '    spec fn grounded(&self)->bool;\n    spec fn permits(&self,t:Self::Transport)->bool;\n    spec fn accepts(')
    for key in ('match result { Ok(n) => n <= 1','match result { Ok(n) => n <= 48'):
        s=change(s,key,'(result.is_ok() ==> forall|t:Self::Transport| #[trigger] final(self).permits(t) ==> old(self).permits(t)),\n            '+('result.is_ok() && old(self).endpoint()==Endpoint::Client ==> final(self).grounded(),\n            ' if '48' in key else '')+key)
    s=change(s,'Some(t) => t.session() == self.session()','Some(t) => self.permits(t) && t.session() == self.session()')
    s=change(s,'Some(h) => h.session() == state.session()', 'Some(h) => h.grounded() && h.session() == state.session()')
    s=s.replace('Some(t) => t.session() == state.session()', 'Some(t) => state.permits(t) && t.session() == state.session()')
    p.write_text(s)
    p=lib.with_name('noise_nk.rs')
    s=(B/'noise_nk.rs').read_text()
    s=change(s,'impl<P:Primitives> Crypto for Handshake<P> {',(HERE/'slots.in').read_text()+'\nimpl<P:Primitives> Crypto for Handshake<P> {\n'+(HERE/'projections.in').read_text())
    s=change(s,'Some((secret,key))=>key@==P::public_model(secret.view())','Some((secret,key))=>secret.view().len()==32 && key@==P::public_model(secret.view())')
    s=change(s,'ok ==> write_relation::<P>','ok ==> P::public_model(secret.view()).len()==32,\n        ok ==> write_relation::<P>')
    s=change(s,'Some(i)=>i.session()==Session','Some(i)=>i.ephemeral().len()==32 && P::public_model(i.ephemeral()).len()==32 && i.session()==Session')
    s=change(s,'        read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)','        ephemeral.len()==32 && P::public_model(ephemeral).len()==32 && read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)')
    s=change(s,'            h.endpoint()==Endpoint::Server,h.stage()==0,', '            private.view().len()==32 ==> h.grounded(),h.endpoint()==Endpoint::Server,h.stage()==0,')
    key='let (ck1,h1,e,ck2,h2)=choose|ck1:Seq<u8>,h1:Seq<u8>,ephemeral:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|\n                      read_relation'
    s=change(s,key,key.replace('                      read_relation','                      ephemeral.len()==32 && P::public_model(ephemeral).len()==32 && read_relation'))
    s=change(s,'                    assert(c.transcript().take(1)', '''                    assert(second@.take(32) =~= P::public_model(e));
                    assert(slots(c,mix_key::<P>(mix_key::<P>(r.chaining(),r.private(),message@.take(32)),e,message@.take(32)),false));
                    assert(server_witness(c,prior.first_ck(),prior.seed(),e));
                    assert(prior.permits(c));
                    assert(c.transcript().take(1)''')
    s=change(s,'                    assert(seq![i.first()]','                    assert(i.first().take(32) =~= P::public_model(i.ephemeral()));\n                    assert(seq![i.first()]')
    p.write_text(s)
    p=lib.with_name('client.rs')
    s=p.read_text().replace('Some(r) => r.valid() && accepted::<P>', 'Some(r) => r.state().grounded() && r.valid() && accepted::<P>').replace('Some(c) => c.valid() && c.approval()==self.approval()', 'Some(c) => self.state().permits(c.transport()) && c.valid() && c.approval()==self.approval()')
    s=change(s,"    ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),","    ensures result.first()==first,approval_matches::<P>(expected,encoded,nonce,result.approval()),")
    s=change(s,"    pub closed spec fn state(&self) -> H", "    pub proof fn initial_endpoint(&self) requires self.valid(), ensures self.state().endpoint()==handshake::Endpoint::Client && self.state().session()==self.session() && self.state().transcript()[0]==self.first(), {}\n    pub closed spec fn state(&self) -> H")
    p.write_text(s)
    p=lib.with_name('server.rs')
    s=p.read_text().replace('    pub closed spec fn valid(&self)->bool {','    pub closed spec fn state(&self)->H {self.state}\n    pub closed spec fn valid(&self)->bool {')
    s=change(s,'    pub closed spec fn state(&self)->H', '    pub proof fn initial_endpoint(&self) requires self.valid(), ensures self.state().endpoint()==handshake::Endpoint::Server && self.state().session()==self.session(), {}\n    pub closed spec fn state(&self)->H')
    s=change(s,'    pub fn offer_length(&self)', '    pub proof fn offer_caps(&self,b:Seq<u8>) requires self.encoded(b), ensures offer::word(b,164)==self.request_limit() && offer::word(b,168)==self.response_limit(), {}\n    pub fn offer_length(&self)')
    s=s.replace('Some((t,q,r))=>t.session()==self.session()', 'Some((t,q,r))=>self.state().permits(t) && t.session()==self.session()')
    s=change(s,'s.endpoint()==handshake::Endpoint::Server && s.stage()==0', 's.grounded() && s.endpoint()==handshake::Endpoint::Server && s.stage()==0')
    s=change(s,'Some(s)=>s.valid() && bound::<P>', 'Some(s)=>s.state().grounded() && s.valid() && bound::<P>')
    p.write_text(s)
    p=lib.with_name('issued.rs')
    s=p.read_text().replace('&&& state.transport().session()==started.session()','&&& started.state().permits(state.transport())\n        &&& state.transport().session()==started.session()')
    p.write_text(s)
    flags=[tool,'--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--import',f'confined_boundary={exports}/confined_boundary.vir','--crate-type','rlib','--num-threads','1','--rlimit','40','--triggers-mode','silent']
    def run(args):
        return subprocess.run([*flags,*args,lib],cwd=work,capture_output=True,text=True,timeout=240)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:raise ValueError((good.stdout+good.stderr)[-6500:])
    changes=[('swap_roles','join','complete','nk::slots(r,ck,false)','nk::slots(r,ck,true)'),
        ('reuse_first_flight','join','complete','a.finish(second)?','a.finish(first)?'),
        ('omit_second_secret','join','complete','e,second.take(32))','e,a.session().key@)')]
    for name,module,method,a,b in changes:
        p=lib.with_name(module+'.rs');s=p.read_text();p.write_text(change(s,a,b))
        bad=run(['--verify-only-module',module,'--verify-function',method]);p.write_text(s)
        if bad.returncode!=1 or not re.search(r'error: (assertion failed|postcondition not satisfied)',bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    if any(sha(ROOT/f)!=h for f,h in pins.items()):raise ValueError('changed inputs')
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in changes],inputs_sha256=pins)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)),indent=2,sort_keys=True))
