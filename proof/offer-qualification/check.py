"""Prove an approved public offer at the exact archive verifier time."""
import argparse,json,os,re,shutil,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'proof/noise-packets'))
from check_executable_observer import capture,sha,strict
HELPER=ROOT/'tee/nitro/examples/verify-public-offer/approval.rs'
NATIVE=ROOT/'tee/nitro/src/verify.rs'
DER=ROOT/'tee/nitro/aws-root.der'
AWS=ROOT/'tee/nitro/tests/fixtures/aws-attestation'
SOURCE=HERE/'offer.rs'

def once(text,a,b):
    if text.count(a)!=1:raise ValueError('changed source anchor: '+a)
    return text.replace(a,b)

def stage(w):
    p=w/'boundary';shutil.copytree(ROOT/'tee/boundary/src',p)
    f=p/'client.rs';s=f.read_text()
    s=once(s,'    spec fn authenticated(evidence: Seq<u8>, claims: Claims) -> bool;',
       '    spec fn authenticated(evidence: Seq<u8>, claims: Claims) -> bool;\n    open spec fn at_call(&self,_e:Seq<u8>,_c:Claims)->bool {true}')
    s=once(s,'Some(c) => Self::authenticated(evidence@, c)','Some(c) => Self::authenticated(evidence@, c) && old(self).at_call(evidence@,c)')
    s=once(s,'Some(r) => r.valid() && accepted::<P>(expected, encoded@, nonce, r, final(first)@)',
       'Some(r) => r.valid() && accepted::<P>(expected, encoded@, nonce, r, final(first)@)\n        && old(primitives).at_call(encoded@.skip(176),r.approval().claims)')
    f.write_text(s)
    f=p/'nitro_client.rs';s=f.read_text()
    s=once(s,'    fn now(&self)->Option<u64>;', '''    open spec fn clock_result(&self,_now:u64)->bool{true}
    fn now(&self)->(v:Option<u64>) ensures v matches Some(t) ==> self.clock_result(t);''')
    s=once(s,'Some(c)=>authenticated::<A>(bytes@,c),None=>true', '''Some(c)=>authenticated::<A>(bytes@,c) && (exists|t:u64,out:attestation::Accepted|
        a.clock_result(t) && #[trigger] attestation::authenticated(a,A::trust_root(),bytes@,t,&out) && maps(&out,c)),None=>true''')
    s=once(s,'    fn verify_evidence(&mut self,bytes:&[u8])->Option<client::Claims> {','''    open spec fn at_call(&self,b:Seq<u8>,c:client::Claims)->bool {
        exists|t:u64,out:attestation::Accepted| self.authority.clock_result(t)
            && #[trigger] attestation::authenticated(&self.authority,A::trust_root(),b,t,&out) && maps(&out,c)
    }
    fn verify_evidence(&mut self,bytes:&[u8])->Option<client::Claims> {''')
    f.write_text(s)
    approved=HELPER.read_text()
    if 'fn root(&self) -> &[u8] { include_bytes!("../aws-root.der") }' not in NATIVE.read_text():raise ValueError('changed selected native root')
    if 'fn now(&self) -> Option<u64> { Some(self.instant) }' not in approved:raise ValueError('changed historical clock')
    if approved.count('        NativeVerifier.root()')!=1:raise ValueError('changed non-test embedded root')
    if 'client::approve(&mut verifier, expected, &challenge, raw_offer, &mut local_first)' not in approved:raise ValueError('changed public approval call')
    aws=DER.read_bytes()
    code=once(SOURCE.read_text(),'// EMBEDDED_NATIVE_DER',f'pub const AWS:&[u8;{len(aws)}]=b"'+''.join(f'\\x{b:02x}' for b in aws)+'";')
    code=checked_projection(approved,code)
    (p/'offer_qualification.rs').write_text(code)
    with (p/'lib.rs').open('a') as out:out.write('\npub mod offer_qualification;\n')
    return p/'lib.rs'

def checked_projection(text,article):
    # Reuse the helper's actual two guards, decode, sole approval and all
    # success receipt fields. Lower Result to Option and hex strings to their
    # byte values at this proof boundary. The original helper also compiles.
    compact=lambda s:''.join(s.split())
    body=text[text.index('    if raw_policy.len()'):text.index('\n}\n\nfn challenge_arg')]
    body='\n'.join(line for line in body.splitlines() if not line.lstrip().startswith('//'))
    lines=body.splitlines()
    guards='\n'.join(lines[:1]+lines[3:7])
    guards=once(guards,'return Err("input too long");','return None;')
    guards=once(guards,'return Err("wrong service limits");','return None;')
    guards=once(guards,'.ok_or("invalid ZTO1 offer")?', '?')
    for token,value in [('POLICY_LIMIT','16384'),('OFFER_LIMIT','12438'),('config::CHANNEL.max_request_bytes','16392'),('config::CHANNEL.max_response_bytes','61440')]:
        guards=once(guards,token,value)
    if compact('\n'.join(lines[1:3]))!=compact("""
        let client_policy: config::ClientPolicy = serde_json::from_slice(raw_policy).map_err(|_| "invalid policy")?;
        let trusted = client_policy.policy()?;
        """):
        raise ValueError('changed policy parsing seam')
    middle=body[body.index('    let deployment ='):body.index('    client::approve(')]
    if compact(middle)!=compact("""
        let deployment=[trusted.deployment.executable,trusted.deployment.model,trusted.deployment.tokenizer,trusted.deployment.configuration];
        let expected=policy::Policy{platform:trusted.platform.as_bytes(),measurement:&trusted.measurement,deployment:&deployment,};
        let verification_time=authority.instant;
        let mut verifier=Attested{authority,noise:noise_initiator(Box::new(snow::resolvers::DefaultResolver)),};
        let mut local_first=Zeroizing::new([0u8;48]);
    """):raise ValueError('changed typed helper wiring')
    ending=body[body.index('    client::approve('):]
    ending=once(ending,'client::approve(','let accepted=client::approve(')
    ending=once(ending,'&mut local_first)','local_first)')
    ending=once(ending,'.ok_or("Nitro evidence or client policy rejected the offer")?;','?;')
    ending=once(ending,'Ok(Receipt {','let receipt=Receipt {')
    ending=once(ending,'    })','    };')
    for old,new in [('hex(&challenge)','challenge'),('hex(&decoded.key)','decoded.key'),
                    ('hex(&Sha256::digest(raw_offer))','offer_sha256'),('hex(&Sha256::digest(raw_policy))','policy_sha256')]:
        ending=once(ending,old,new)
    article=once(once(article,'    // NORMAL_INPUT_AND_DECODE_GUARDS',guards),'    // NORMAL_APPROVAL_AND_RECEIPT',ending)
    cfg=(ROOT/'tee/nitro/src/config.rs').read_text()
    blocks=[
        'pub const PLATFORM: &str = "aws-nitro-enclaves-v1";',
        'pub const MAX_INPUT: usize = 16 * 1024;',
        'pub const MAX_OUTPUT: usize = 60 * 1024;',
        'max_request_bytes: (MAX_INPUT + 8) as u32,',
        'max_response_bytes: MAX_OUTPUT as u32,',
        'let pcrs = [hex::<48>(&self.pcr0)?, hex::<48>(&self.pcr1)?, hex::<48>(&self.pcr2)?,];',
        'measurement: measurement(&pcrs),',
        'Sha256::digest(confined_boundary::attestation_acceptance::measurement_preimage(pcrs)).to_vec()',
    ]
    if not all(compact(b) in compact(cfg) for b in blocks):
        raise ValueError('changed selected policy conversion')
    if 'Sha256::digest(bytes).into()' not in NATIVE.read_text():
        raise ValueError('changed native receipt hash primitive')
    return article

def runtime(w,root):
    lib=w/'native';lib.mkdir()
    b=lib/'boundary';b.mkdir()
    config=(ROOT/'tee/boundary/Cargo.toml').read_text().replace('../../.tools/verus-source/source/vstd',str(ROOT/'.tools/verus-source/source/vstd'))
    (b/'Cargo.toml').write_text(config+'\n[lib]\npath='+json.dumps(str(root))+'\n')
    tee=lib/'tee';tee.mkdir()
    (tee/'Cargo.toml').write_text('[package]\nname="confined-tee"\nversion="0.1.0"\nedition="2021"\n[lib]\npath='+json.dumps(str(ROOT/'tee/src/lib.rs'))+'''
[dependencies]
confined-boundary={path="../boundary"}
sha2="=0.10.9"
zeroize={version="=1.8.2",features=["alloc"]}
snow={version="=0.10.0",default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}
''')
    (lib/'Cargo.toml').write_text('''[package]
name="archived-offer"
version="0.1.0"
edition="2021"
[[bin]]
name="archived-offer"
path="archive.rs"
[dependencies]
confined-boundary={path="boundary"}
confined-tee={path="tee"}
sha2="=0.10.9"
openssl="0.10"
serde={version="1",features=["derive"]}
serde_json="1"
serde_cbor={version="0.11",features=["tags"]}
zeroize={version="=1.8.2",features=["alloc"]}
snow={version="=0.10.0",default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}
[patch.crates-io]
snow={path='''+json.dumps(str(ROOT/'tee/vendor/snow'))+'}\n')
    actual='\n'.join(f'#[path={json.dumps(str(src))}] mod {name};' for name,src in [
        ('selected_verifier',NATIVE),('config',ROOT/'tee/nitro/src/config.rs'),('approval',HELPER)])
    (lib/'archive.rs').write_text(once((HERE/'archive.rs').read_text(),'// ORIGINAL_MODULES',actual))
    shutil.copyfile(ROOT/'tee/Cargo.lock',lib/'Cargo.lock')
    capture(['cargo','metadata','--offline','--format-version=1'],lib)
    from check_flight_history import dependencies
    locked=dependencies(lib/'Cargo.lock')
    if not locked or not locked<=dependencies(ROOT/'tee/Cargo.lock'):raise ValueError('changed archive checker dependencies')
    capture(['cargo','build','--release','--locked','--offline'],lib)
    data=json.loads(capture([lib/'target/release/archived-offer',AWS/'att_doc_sample.bin'],lib)[1])
    if data['document_sha256']!=sha(AWS/'att_doc_sample.bin') or data['embedded_root_sha256']!=sha(DER):raise ValueError('changed archived input')
    return data

def semantic(w,v,root):
    d=root.parent
    changes=[
        ('clock returns another observed second','offer_qualification','now','Some(self.instant)','Some(0)'),
        ('authority root differs from selected DER','offer_qualification','root','fn root(&self)->&[u8]{AWS}','fn root(&self)->&[u8]{&[]}'),
        ('approval discards originating call witness','client','approve','Self::authenticated(evidence@, c) && old(self).at_call(evidence@,c)','Self::authenticated(evidence@, c)'),
        ('approval uses another challenge','offer_qualification','verify_decoded','expected, &challenge, raw_offer, local_first)','expected, &[0u8;32], raw_offer, local_first)'),
        ('receipt time differs from checked time','offer_qualification','verify_decoded','let verification_time=authority.instant;','let verification_time=0u64;'),
        ('receipt identifies policy as offer','offer_qualification','verify_decoded','let offer_sha256=authority.hash256(raw_offer);','let offer_sha256=authority.hash256(raw_policy);'),
        ('measurement differs from decoded PCRs','offer_qualification','verify_decoded','&att::measurement_preimage(pcrs)','&att::measurement_preimage(&[[0u8;48];3])'),
    ]
    out={}
    for name,mod,func,a,b in changes:
        p=d/(mod+'.rs');before=p.read_text();p.write_text(once(before,a,b))
        try:rc,log=capture([v,'--crate-type','lib','--crate-name','confined_boundary','--triggers-mode','silent',
                            '--verify-only-module',mod,'--verify-function','*'+func,root],w,ok=False)
        finally:p.write_text(before)
        diag=sorted(set(re.findall(r'^error: (precondition not satisfied|postcondition not satisfied|assertion failed)$',log,re.M)))
        if not rc or not diag or p.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'rlimit|time.?out|resource limit|error\[E',log,re.I):
            raise ValueError('no semantic failure for '+name+'\n'+log)
        out[name]=diag
    return out

def run(w,v):
    root=stage(w)
    count=strict([v,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','4','--rlimit','60','--triggers-mode','silent','--no-cheating',root],w)
    return report(v,root,count,semantic(w,v,root),runtime(w,root))

def report(v,root,count,mutants,data):
    files=[Path(__file__),SOURCE,HERE/'archive.rs',HELPER,HELPER.with_name('main.rs'),NATIVE,ROOT/'tee/nitro/src/config.rs',
           DER,AWS/'att_doc_sample.bin',AWS/'provenance.json',ROOT/'tee/Cargo.lock',ROOT/'tee/src/channel.rs',
           ROOT/'proof/noise-packets/check_flight_history.py',ROOT/'proof/noise-packets/check_executable_observer.py']
    original=ROOT/'tee/boundary/src'
    return {'schema':1,'verified_boundary_and_receipt':count,'archived_aws':data,'semantic_controls':mutants,
            'inputs_sha256':{str(f.resolve().relative_to(ROOT)):sha(f) for f in files},
            'production_boundary_sha256':{str(f.relative_to(original)):sha(f) for f in sorted(original.rglob('*.rs'))},
            'staged_boundary_sha256':{str(f.relative_to(root.parent)):sha(f) for f in sorted(root.parent.rglob('*.rs'))},
            'tools_sha256':{n:sha(v.parent/n) for n in ['verus','rust_verify','vstd.vir','z3']},
            'scope':'Same-call software acceptance at the historical observation second, with the single compiled DER root. '
                    'The proof begins at the parsed client-policy fields and typed receipt values. '
                    'Historical original AWS sample exercises its original signature and certificate path and is rejected by the service document gate. '
                    'External signed release, trusted observer time and challenge generation, genuine measured issuance, native crypto and a successful application exchange remain separate.'}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    q=p.parse_args()
    if not q.verus:p.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='offer-qualification-') as tmp:record=run(Path(tmp),q.verus.resolve())
    print(json.dumps(record,indent=2,sort_keys=True))
