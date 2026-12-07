"""Replay the selected client's attestation-to-output source theorem."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BASE=HERE.parent/'packaged-offer'
loader=importlib.util.spec_from_file_location('session_packaged',BASE/'check.py')
packaged=importlib.util.module_from_spec(loader)
loader.loader.exec_module(packaged)
once,sha,strict,capture=packaged.fields.once,packaged.fields.sha,packaged.fields.strict,packaged.fields.capture
BASE_HASH='8651e7a32f0e730069855a45589d37f35557af55c0c0f97b6500ad1f084d17ea'

def stage(work):
    if sha(BASE/'evidence.json')!=BASE_HASH:
        raise ValueError('changed packaged-policy article')
    root=packaged.stage(work)
    for name,h in json.loads((BASE/'evidence.json').read_bytes())['staged_modules_sha256'].items():
        if sha(root.with_name(name))!=h:raise ValueError('changed predecessor stage '+name)
    # Make the two existing array-fill instantiations explicit. The combined
    # module changes solver trigger selection; these are proofs about the same
    # ordinary [false;5] and [0u8;48] expressions, with no executable change.
    p=root.with_name('attestation_path.rs');s=p.read_text()
    s=once(s,'proof {assert(state.seen@ =~=', 'proof {vstd::array::axiom_spec_array_fill_for_copy_type::<bool,5>(false); assert(state.seen@ =~=')
    s=once(s,'let mut out=[0u8;48];let mut i=0usize;', 'let mut out=[0u8;48];let mut i=0usize; proof {vstd::array::axiom_spec_array_fill_for_copy_type::<u8,48>(0u8);}')
    p.write_text(s)
    p=root.with_name('offer_qualification.rs')
    p.write_text(once(p.read_text(),'proof fn pcr_injective','pub proof fn pcr_injective'))
    p=root.with_name('client.rs');s=p.read_text()
    s=once(s,'pub struct Claims {','pub struct Claims {\n    #[cfg(verus_keep_ghost)] pub verification_second:Ghost<u64>,')
    s=once(s,'    pub proof fn endpoint_binding(&self)','''    pub proof fn initial_counters(&self)
        requires self.valid(), ensures self.transport().sent().len()==0,self.transport().received().len()==0, {}
    pub proof fn endpoint_binding(&self)''')
    s=once(s,'    ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),',
        '    ensures result.first()==first,approval_matches::<P>(expected,encoded,nonce,result.approval()),')
    # This is the actual state advanced by send_request, not an arbitrary traffic state.
    s=once(s,'&& a.transport().session()==self.transport().session()', '''&& a.transport().sent()==self.transport().sent().push(final(record)@)
                && a.transport().received()==self.transport().received()
                && a.transport().endpoint()==self.transport().endpoint()
                && a.transport().session()==self.transport().session()''')
    p.write_text(s)
    p=root.with_name('nitro_client.rs');s=p.read_text()
    s=once(s,'let claims=client::Claims {platform:', 'let claims=client::Claims {#[cfg(verus_keep_ghost)] verification_second:Ghost(now),platform:')
    s=once(s,'Some(c)=>exists|out:attestation::Accepted|','Some(c)=>c.verification_second@==now && (exists|out:attestation::Accepted|')
    s=once(s,'attestation::authenticated(a,root@,bytes@,now,&out) && maps(&out,c),None',
           'attestation::authenticated(a,root@,bytes@,now,&out) && maps(&out,c)),None')
    s=once(s,'a.clock_result(t) && #[trigger]', 't==c.verification_second@ && a.clock_result(t) && #[trigger]')
    s=once(s,'self.authority.clock_result(t)\n', 't==c.verification_second@ && self.authority.clock_result(t)\n')
    p.write_text(s)
    p=root.with_name('stream.rs');s=p.read_text()
    s=once(s,'pub struct Checked<S: Raw> { inner: S }','pub struct Checked<S: Raw> { inner:S, #[cfg(verus_keep_ghost)] flush_log:Ghost<Seq<Seq<u8>>> }')
    s=once(s,'{ Self { inner } }','{ Self { inner, #[cfg(verus_keep_ghost)] flush_log:Ghost(Seq::empty()) } }')
    s=once(s,'    fn read_exact(&mut self, bytes:', '    closed spec fn flushed(&self)->Seq<Seq<u8>> {self.flush_log@}\n    fn read_exact(&mut self, bytes:')
    s=once(s,'{ self.inner.flush_once() }','''{
        let ok=self.inner.flush_once();
        proof { if ok {self.flush_log=Ghost(self.flush_log@.push(self.observed()));} }
        ok
    }''')
    p.write_text(s)
    p=root.with_name('effects.rs');s=p.read_text()
    s=once(s,'pub trait Io {','pub trait Io {\n    spec fn flushed(&self)->Seq<Seq<u8>>;')
    s=once(s,'ensures final(bytes)@.len()==old(bytes)@.len(),final(self).observed()==old(self).observed(),',
        'ensures final(self).flushed()==old(self).flushed(),final(bytes)@.len()==old(bytes)@.len(),final(self).observed()==old(self).observed(),')
    s=once(s,'ensures final(self).received()==old(self).received(),\n            exists|n:int|',
        'ensures final(self).flushed()==old(self).flushed(),final(self).received()==old(self).received(),\n            exists|n:int|')
    s=once(s,'ensures final(self).observed()==old(self).observed(),final(self).received()==old(self).received(),',
        'ensures final(self).flushed()==(if ok {old(self).flushed().push(old(self).observed())} else {old(self).flushed()}),final(self).observed()==old(self).observed(),final(self).received()==old(self).received(),')
    s=once(s,'ensures final(io).observed()==old(io).observed(),final(bytes)@.len()==old(bytes)@.len(),',
        'ensures final(io).flushed()==old(io).flushed(),final(io).observed()==old(io).observed(),final(bytes)@.len()==old(bytes)@.len(),')
    s=once(s,'ensures final(io).received()==old(io).received(),\n        extension',
        'ensures result is Ok ==> final(io).flushed()==old(io).flushed().push(final(io).observed()),final(io).received()==old(io).received(),\n        extension')
    s=once(s,'ensures report.events@==prior.push(event),',
        'ensures report.result is Ok ==> final(io).flushed()==old(io).flushed().push(final(io).observed()),report.events@==prior.push(event),')

    s=once(s,'&& c.transport().transcript().len()==2\n', '''&& old(primitives).at_call(final(offer_buffer)@.take(n).skip(176),c.approval().claims)
            && final(io).flushed()==old(io).flushed().push(old(io).observed()+frame(nonce@)).push(final(io).observed())
            && report.events@.len()==2 && final(io).observed()==(old(io).observed()+frame(nonce@))+frame(c.transport().transcript()[0])
            && report.events@[1].bytes()==c.transport().transcript()[0]
            && c.transport().transcript().len()==2
''')
    s=once(s,'Some(c)=>Report {result:Ok(c),events:Ghost(events)},','''Some(c)=>{
            proof {
                assert(c.approval()==accepted.approval());
                assert(old(primitives).at_call(encoded.skip(176),c.approval().claims));
                assert(accepted.first()==first@);
                assert(c.transport().transcript()[0]==first@);
                assert(events[1].bytes()==first@);
                assert(io.observed()==(base+frame(nonce@))+frame(first@));
                assert(io.received()==(old(io).received()+frame(encoded))+frame(c.transport().transcript()[1]));
            }
            Report {result:Ok(c),events:Ghost(events)}
        },''')
    s=once(s,'&& code==final(plaintext)@[9],Err(_)=>true },','''&& code==final(plaintext)@[9]
            && report.events@.len()==2
            && final(io).flushed()==old(io).flushed().push(old(io).observed()+frame(report.events@[0].bytes())).push(final(io).observed())
            && n+16<=final(incoming)@.len()
            && final(io).received()==old(io).received()+frame(final(incoming)@.take(n+16))
            && final(io).observed()==(old(io).observed()+frame(report.events@[0].bytes()))+frame(report.events@[1].bytes())
            && report.events@[1].bytes()==D::digest(final(incoming)@.take(n+16))@
            && exists|after:T| after.session()==session.transport().session()
                && after.transcript()==session.transport().transcript() && after.endpoint()==session.transport().endpoint()
                && after.sent()==session.transport().sent().push(report.events@[0]->Encrypted_plaintext)
                && after.received()==session.transport().received()
                && #[trigger] after.incoming(final(incoming)@.take(n+16))==Some(final(plaintext)@.take(n as int)),
            Err(_)=>true },''')
    p.write_text(s)
    p=root.with_name('attested_client_session.rs');p.write_text((HERE/'session.rs').read_text())
    with root.open('a') as f:f.write('\npub mod attested_client_session;\n')
    return root

PROTOCOL=ROOT/'tee/nitro/src/protocol.rs'
CLI=ROOT/'tee/nitro/src/bin/client.rs'
CHANNEL=ROOT/'tee/src/channel.rs'
VERIFIER=ROOT/'tee/nitro/src/verify.rs'


def ordered(path, fragments):
    s=''.join(path.read_text().split())
    at=0
    for part in fragments:
        part=''.join(part.split())
        pos=s.find(part,at)
        if pos<0:raise ValueError('changed ordinary client path in '+str(path)+': '+part)
        at=pos+len(part)


def sources():
    ordered(VERIFIER,['impl confined_boundary::nitro_client::Authority for NativeVerifier',
        'fn root(&self) -> &[u8] { include_bytes!("../aws-root.der") }',
        'fn now(&self) -> Option<u64> { Some(SystemTime::now().duration_since(UNIX_EPOCH).ok()?.as_secs()) }'])
    ordered(PROTOCOL,['pub fn connect_nitro(', 'ClientStart::new(resolver).map_err(failed)?.into_effect_parts()',
        'authority:crate::verify::NativeVerifier,noise:confined_tee::channel::noise_initiator(resolver)',
        'connect_with(stream,policy,nonce,primitives)','let deployment=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration]',
        'effects::connect(&mut Checked::new(StreamIo(stream)),&mut primitives,expected,&nonce,&mut offer)',
        '.result.map(ClientSession::from_established)', 'pub fn request(', 'let session=session.into_established()',
        'if body.len()>maximum_request as usize','effects::request::<_,_,ReceiptHash>(&mut Checked::new(StreamIo(stream)),session,&[0;8],body,',
        '.result.map_err(effect_failed)?','exact.as_mut_slice().copy_from_slice(&plaintext.as_slice()[..n])',
        'Response::from_adapter_parts(exact,code)'])
    ordered(CHANNEL,['pub fn from_adapter_parts(', '0=>ResponseStatus::Complete,1=>ResponseStatus::Rejected,',
        'storage.len()<RESPONSE_HEADER || (code!=0 && storage.len()!=RESPONSE_HEADER)',
        'pub fn body(&self) -> &[u8] { &self.storage.as_slice()[RESPONSE_HEADER..] }',
        'pub fn from_established(established:checked_client::Established<SnowTransport>)->Self {Self {established}}',
        'pub fn into_established(self)->checked_client::Established<SnowTransport> { self.established }'])
    ordered(CLI,['let authorized = authorize(status == ResponseStatus::Complete, body)', '.write_to(&mut ClientOutput(open()?))',
        'let config: ClientPolicy = serde_json::from_slice(&policy_bytes)?','let policy = config.policy()?',
        'protocol::connect_nitro(&mut stream,&policy,','let input = read_prompt(',
        'let body = protocol::encode_request(','let response = protocol::request(&mut stream, session, &body)?',
        'release_response(response.status(), response.body(), || {unbuffered(&std::io::stdout())})?'])


def runtime(w,root):
    spec=importlib.util.spec_from_file_location('session_host_setup',BASE/'build_helper.py')
    helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper)
    prep=w/'erased';prep.mkdir()
    host=helper.sources(prep)
    p=host/'boundary/Cargo.toml'
    p.write_text(once(p.read_text(),str(prep/'stage/boundary/lib.rs'),str(root)))
    native=PROTOCOL.read_text()
    raw=native[native.index("struct StreamIo<'a,S>"):native.index('// Compatibility adapter only')]
    code=once((HERE/'vectors.rs').read_text(),'// STREAM_AND_RECEIPT_PRIMITIVES',raw)
    (host/'session_probe.rs').write_text(code)
    p=host/'Cargo.toml'
    # These vectors stop before PKI. System OpenSSL keeps this host-only probe
    # small; no native cryptographic implementation result is inferred from it.
    p.write_text(once(p.read_text(),',features=["vendored"]','')+'\n[[bin]]\nname="client-session-probe"\npath="session_probe.rs"\n')
    metadata=json.loads(capture(['cargo','metadata','--format-version','1','--offline'],host)[1])
    subset=helper.registry_packages(host/'Cargo.lock')
    if not subset or not subset<=helper.registry_packages(helper.LOCK):raise ValueError('changed native dependencies')
    capture(['cargo','build','--release','--locked','--offline','--bin','client-session-probe'],host)
    data=json.loads(capture([Path(metadata['target_directory'])/'release/client-session-probe'],host)[1])
    if len(data)!=5 or not all(v is True for v in data.values()):raise ValueError('incomplete ordinary stop probes')
    return data

CONTROLS=[
 ('stamp_another_clock_second','nitro_client','verify_claims_at','verification_second:Ghost(now)','verification_second:Ghost(0u64)'),
 ('lose_clock_value_seen_by_attestation','nitro_client','verify_claims','verify_claims_at(a,a.root(),bytes,now)','verify_claims_at(a,a.root(),bytes,0u64)'),
 ('retain_another_clock_in_signed_witness','attested_client_session','signed_session',
  'let t=a.claims.verification_second@;\n        let out','let t=0u64;\n        let out'),
 ('permit_incomplete_status','attested_client_session','authorize','stdout::authorize(code==0,slice)','stdout::authorize(true,slice)'),
 ('wrong_request_id','attested_client_session','authorize','session,&ID,body','session,&[1u8;8],body'),
 ('authorize_record_header','attested_client_session','authorize','slice_subrange(plain,10,n)','slice_subrange(plain,0,n)'),
 ('ignore_actual_frame_flush_result','effects','write_frame','if !io.flush() { return Err(Error::Io); }','let _=io.flush();'),
 ('drop_receipt_flush_failure','effects','request','if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }\n    Report {result:Ok((code,n-16))','if let Err(_)=emitted.result {}\n    Report {result:Ok((code,n-16))'),
]


def controls(work,v,root):
    rejected={}
    for name,mod,fun,old,new in CONTROLS:
        p=root.with_name(mod+'.rs');before=p.read_text()
        p.write_text(once(before,old,new))
        try:
            rc,log=capture([v,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','2',
                    '--triggers-mode','silent','--rlimit','60','--verify-only-module',mod,'--verify-function','*'+fun,root],work,ok=False)
        finally:p.write_text(before)
        errors=sorted(set(re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',log,re.M)))
        if not rc or not errors or p.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'rlimit|time.?out|resource limit|error\[E',log,re.I):
            raise ValueError('missing semantic failure for '+name+'\n'+log)
        rejected[name]=errors
    return rejected


def run(work,v):
    sources()
    packaged.selected_parents(v)
    root=stage(work)
    n=strict([v,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','4',
              '--triggers-mode','silent','--rlimit','60','--no-cheating',root],work)
    ctrl=controls(work,v,root)
    runtime_results=runtime(work,root)
    inputs=[Path(__file__),HERE/'session.rs',HERE/'vectors.rs',BASE/'evidence.json',BASE/'check.py',BASE/'build_helper.py',
            *packaged.PARENTS.keys(),PROTOCOL,CLI,CHANNEL,VERIFIER,ROOT/'tee/nitro/src/config.rs',ROOT/'tee/nitro/aws-root.der',
            ROOT/'tee/boundary/src/effects.rs',ROOT/'tee/boundary/src/client.rs',ROOT/'tee/boundary/src/stream.rs',
            ROOT/'tee/boundary/src/stdout.rs',ROOT/'tee/boundary/src/nitro_client.rs',ROOT/'tee/Cargo.lock']
    return {'schema':1,'strict_session_boundary':n,'semantic_controls':ctrl,'erased_stops':runtime_results,
            'inputs_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in inputs},
            'staged_boundary_sha256':{str(p.relative_to(root.parent)):sha(p) for p in sorted(root.parent.rglob('*.rs'))},
            'tools_sha256':{key:sha(v.parent/key) for key in ['verus','rust_verify','vstd.vir','z3']},
            'scope':'One selected source session from packaged raw policy and real verifier clock result through receipt-flushed complete output authorization. '
            'No successful deployment attestation, physical time, live network delivery or native crypto theorem is supplied by the policy and stop probes.'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=p.parse_args()
    if not args.verus:p.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='attested-client-session-') as tmp:evidence=run(Path(tmp),args.verus.resolve())
    print(json.dumps(evidence,indent=2,sort_keys=True))
