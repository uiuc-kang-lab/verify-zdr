"""Verify private model return gated by the actual public dummy-client exchange."""
import argparse,json,os,re,shutil,sys,tempfile
from pathlib import Path
import check_dummy_client as dummy
HERE,ROOT=dummy.HERE,dummy.ROOT
NOISE=ROOT/'proof/noise-packets'
sys.path.insert(0,str(NOISE))
import check_ideal_port_events as events
from check_executable_observer import capture,sha,strict
BOUND=dummy.HERE/'dummy-client-evidence.json'
JOINT=HERE/'joint_environment_evidence.json'
MODEL=ROOT/'proof/model-decoder/approved-checkpoint-evidence.json'
once=events.once

def paid(s,fn,anchor,clause):
    return dummy.post(s,fn,anchor,clause)

def stage_boundary(w):
    b=w/'boundary';b.mkdir()
    effect,_,_=dummy.stage(b)
    evidence=json.loads(BOUND.read_bytes())
    tree={p.name:sha(p) for p in (b/'src').glob('*.rs')}
    if tree!=evidence['staged_boundary_sha256']:raise ValueError('changed dummy-client boundary')
    source=effect.read_text()
    source=once(source,'pub trait Io {','pub trait Io {\n    spec fn flushed(&self)->Seq<Seq<u8>>;')
    for op in ['fn read_exact(&mut self','fn write_all(&mut self']:
        source=paid(source,op,'ensures',' final(self).flushed()==old(self).flushed(),')
    source=paid(source,'fn flush(&mut self)','ensures',' final(self).flushed()==if ok {old(self).flushed().push(old(self).observed())}else{old(self).flushed()},')
    source=paid(source,'pub fn read_frame','ensures',' final(io).flushed()==old(io).flushed(),')
    one=' final(io).flushed()==old(io).flushed().push(final(io).observed()),'
    source=paid(source,'pub fn write_frame','ensures',' result is Ok ==> '+one)
    source=paid(source,'fn emit<','ensures',' report.result is Ok ==> '+one)
    twice=' final(io).flushed().len()==old(io).flushed().len()+2 && final(io).flushed().last()==final(io).observed(),'
    source=paid(source,'pub fn request<I:Io','ensures',' report.result is Ok ==> '+twice)
    source=paid(source,'pub fn exchange<I:Io','ensures',' result is Ok ==> '+twice)
    mark='pub closed spec fn approval(&self)->client::Approval {self.established.approval()}'
    source=once(source,mark,mark+'''
    pub fn application_limits(&self)->(limits:(u32,u32))
        requires self.valid(),ensures limits.0==self.approval().max_request,limits.1==self.approval().max_response,
    {self.established.limits()}''')
    effect.write_text(source)
    stream=b/'src/stream.rs';t=stream.read_text()
    t=once(t,'pub struct Checked<S: Raw> { inner: S }','pub struct Checked<S: Raw> { inner: S, flushed:Ghost<Seq<Seq<u8>>> }')
    t=once(t,'{ Self { inner } }','{ Self { inner,flushed:Ghost(Seq::empty()) } }')
    t=once(t,'impl<S: Raw> effects::Io for Checked<S> {','impl<S: Raw> effects::Io for Checked<S> {\n    closed spec fn flushed(&self)->Seq<Seq<u8>>{self.flushed@}')
    t=once(t,'fn flush(&mut self) -> bool { self.inner.flush_once() }','''fn flush(&mut self) -> bool {
        let ok=self.inner.flush_once();
        if ok {proof {self.flushed=Ghost(self.flushed@.push(self.inner.observed()));}}
        ok
    }''')
    stream.write_text(t)
    return b/'src/lib.rs'

def libraries(w,v,b):
    counts=events.model_export(w,v)
    base=[v,'--crate-type','lib','--num-threads','4','--triggers-mode','silent','--no-cheating','--out-dir',w,'--compile']
    counts['boundary']=strict([*base,'--crate-name','confined_boundary','--rlimit','60','--export',w/'boundary.vir',b],w)
    counts['joint_environment']=strict([*base,'--crate-name','joint_environment','--export',w/'joint.vir',HERE/'joint_environment.rs'],w)
    return counts

def stage_model(w):
    p=w/'producer';p.mkdir(exist_ok=True)
    shutil.copytree(ROOT/'tee/producer/src',p/'src',dirs_exist_ok=True)
    lib=p/'src/lib.rs'
    original=once(lib.read_text(),'#[cfg(verus_keep_ghost)]\npub mod startup;','pub mod startup;')
    lib.write_text(original+'\npub mod ideal_private_completion;\n')
    shutil.copyfile(HERE/'ideal_private_completion.rs',p/'src/ideal_private_completion.rs')
    return lib

def producer_flags(w,v):
    flags=[v,'--crate-type','lib','--crate-name','confined_producer','--num-threads','2','--triggers-mode','silent','--out-dir',w,'-L',f'dependency={w}']
    for name,alias in [('tokenizer_std_specs','std'),('confined_inference','inference'),('confined_boundary','boundary'),('joint_environment','joint')]:
        flags+=['--import',f'{name}={w}/{alias}.vir','--extern',f'{name}={w}/lib{name}.rlib']
    return flags

def runtime_package(w,b,prod):
    dummy.package(w,b.parent.parent)
    manifest=w/'Cargo.toml'
    extra='confined-producer={path="producer"}\nconfined-inference={path='+json.dumps(str(ROOT))+',features=["decoder","tokenizer"]}\n'
    manifest.write_text(manifest.read_text()+extra)
    pk=(ROOT/'tee/producer/Cargo.toml').read_text().replace('path = "../.."','path = '+json.dumps(str(ROOT))).replace('path = "../../.tools/verus-source/source/vstd"','path = '+json.dumps(str(ROOT/'.tools/verus-source/source/vstd')))
    (prod.parent.parent/'Cargo.toml').write_text(pk)
    expected=json.loads((ROOT/'tee/nitro/local-validation.json').read_text())['real_model_encrypted_session']['model_sha256']
    source=(HERE/'dummy_client_vectors.rs').read_text().replace('use measured_client_wire::ClientWire;','')
    pre,session=source.split('fn session(',1)
    head,body=session.split('    let init=ClientWire::start',1)
    head=once(head,'response_body:usize)->Vec<u8>','response_body:usize,model:&Checkpoint<Reader,Selected>,cache:&mut[u32])->Vec<u8>')
    head=once(head,'[11;32],[12;32],[13;32]','[11;32],Selected::DIGEST,[13;32]')
    head=once(head,'    let peer=thread::spawn(move||{','''    let (length_sender,length_receiver)=std::sync::mpsc::channel::<ideal::ResponseLength>();
    let public_length_from_functionality=length==13 && matches!(case,Case::Good);
    let peer=thread::spawn(move||{''')
    head=once(head,'dummy_epoch::answer(ready,&mut link,response_body).is_ok()', '''
                let public_len=if public_length_from_functionality{let n=length_receiver.recv().unwrap().bytes();assert_eq!(n,5);n}else{response_body};
                dummy_epoch::answer(ready,&mut link,public_len).is_ok()''')

    end=body[body.index('    drop(client.writer.take())'):body.index('fn main(){')]
    end=once(end,'    let authorized=', '''    if public_length_from_functionality{
        assert_eq!(response.len(),35);assert_eq!(&response[..4],&31u32.to_be_bytes());
    }
    let authorized=''')
    article=(HERE/'ideal_private_completion_vectors.rs').read_text()
    for anchor,value in [('// IMPORTED_PEER_AND_TRANSPORT',pre),('// PRODUCTION_RECEIPT_HASH',(w/'receipt_hash.rs').read_text()),
                         ('// IMPORTED_SESSION_START','fn session('+head),('// IMPORTED_SESSION_END',end),
                         ('MODEL_DIGEST',','.join(map(str,bytes.fromhex(expected))))]:
        article=once(article,anchor,value)
    (w/'client.rs').write_text(article)
    return expected

def runtime(w,b,p,weights):
    expected=runtime_package(w,b,p)
    cmd=['cargo','build','--offline','--release','--bin','ideal-client-vectors','--target-dir',w/'target']
    capture(cmd,w)
    packages=dummy.server.registry(w/'Cargo.lock')
    if not packages or not packages<=dummy.server.registry(ROOT/'tee/Cargo.lock'):raise ValueError('unlocked dependency')
    env=os.environ|{'RUST_MIN_STACK':'16777216'}
    run=dummy.subprocess.run([w/'target/release/ideal-client-vectors',weights],cwd=w,env=env,text=True,capture_output=True,timeout=1800)
    msg='ten fresh Noise sessions: one true-ID model success and two model rejections released, seven failures released nothing'
    body=re.fullmatch(r'selected private record ([0-9a-f]+)\n'+re.escape(msg)+r'\n?',run.stdout)
    if run.returncode or body is None:raise ValueError('private fixture failed '+run.stdout+run.stderr)
    cases={
      'cross-owner flush witness':("fn forbidden<'a,'b>(p:ideal::Pending<'a,Reader,Selected>,f:ideal::Flush<'b>){let _=p.release(f);}",'lifetime may not live long enough'),
      'consumed result redeemed twice':("fn forbidden<'a>(p:ideal::Pending<'a,Reader,Selected>,f:ideal::Flush<'a>,g:ideal::Flush<'a>){let _=p.release(f);let _=p.release(g);}",'E0382'),
       'response-length leakage has no body':("fn forbidden(l:ideal::ResponseLength){let _=l.record;}",'E0609'),
      'public wire sees private answer':("fn forbidden<'a>(l:ideal::Length<'a>){let _=l.record;}",'E0609'),
      'read private answer before flush':("fn forbidden<'a>(p:ideal::Pending<'a,Reader,Selected>){let _=p.value;}",'E0616'),
    }
    main=w/'client.rs';original=main.read_text()
    for name,(addition,reason) in cases.items():
        main.write_text(original+'\n'+addition+'\n')
        try:rc,log=capture(cmd,w,ok=False)
        finally:main.write_text(original)
        if not rc or reason not in log:raise ValueError('missing compile control '+name+'\n'+log)
    return {'coverage':msg,'positive_record_hex':body[1],'positive_synthetic_body_hex':'2020202020','positive_response_ciphertext_bytes':31,'production_weight_bytes':weights.stat().st_size,'selected_sha256':expected,'registry_packages':len(packages),
            'compile_controls':{k:v[1] for k,v in cases.items()}}

def semantic(w,v,b,p):
    impl=p.with_name('ideal_private_completion.rs')
    base=producer_flags(w,v)
    cases=[
        ('approve a different model slot',impl,'start','&policy.deployment[1],&pin','&policy.deployment[2],&pin'),
        ('invoke on a different true request',impl,'submit','model.invoke(body,&mut output)','model.invoke(&[],&mut output)'),
        ('use the synthetic ID for the true record',impl,'submit','record.extend_from_slice(&id);','record.extend_from_slice(&[0u8;8]);'),
        ('ignore failed dummy exchange',impl,'exchange','dummy_client::exchange::<I,C,D>(self.ready,io,length.length)?;',
         'let _=dummy_client::exchange::<I,C,D>(self.ready,io,length.length);'),
        ('leak a different response length',impl,'response_length','body:self.value.record.len()-10','body:self.value.record.len()-9'),
        ('redeem for a different owner',impl,'release','if self.value.address.0!=flushed.address.0 || self.value.address.1!=flushed.address.1 || self.length!=flushed.length',
         'if self.length!=flushed.length'),
        ('drop an authorized private release',impl,'complete','Ok(pending.release(flushed))','Ok(None)'),
        ('treat a full write as a successful flush',b.with_name('effects.rs'),'write_frame','if !io.flush() { return Err(Error::Io); }','if false { return Err(Error::Io); }')
    ]
    results={}
    for name,path,func,original,mutant in cases:
        before=path.read_text();path.write_text(once(before,original,mutant))
        try:
            flags=[*base,'--verify-only-module','ideal_private_completion','--verify-function','*'+func,p] if path==impl else [
                v,'--crate-name','confined_boundary','--crate-type','lib','--triggers-mode','silent','--verify-only-module','effects','--verify-function',func,b]
            rc,log=capture(flags,w,ok=False)
        finally:path.write_text(before)
        diagnostic=re.findall(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if (not rc or not diagnostic or path.name+':' not in log
            or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
            or re.search(r'rlimit|timed? ?out|resource limit|error\[E',log,re.I)):
            raise ValueError('missing semantic rejection '+name+'\n'+log)
        results[name]=sorted(set(diagnostic))
    return results

def tree(p):
    return {str(f.relative_to(p)):sha(f) for f in sorted(p.rglob('*.rs'))}

def parents():
    expected={BOUND:'2e1c4d184486db3a3b67ab688ae29cabf51b4b243ddd9a3b3c11c12519f9e788',JOINT:'e3d2f927009d18b7c79a14045dc516ec3ce16e904fab1a254cbb46deee237729',MODEL:'6c7c253f805ba3ae2cfe2242df30631af6d6bc139a77ea5732aab6c61088c957'}
    for path,h in expected.items():
        if sha(path)!=h:raise ValueError('changed proof parent '+str(path))
        data=json.loads(path.read_bytes())
        for file,digest in data.get('inputs_sha256',data.get('input_sha256',{})).items():
            if sha(ROOT/file)!=digest:raise ValueError('changed proof input '+file)
    return expected

def report(v,b,p,counts,controls,run):
    source=[Path(__file__),HERE/'ideal_private_completion.rs',HERE/'ideal_private_completion_vectors.rs',Path(dummy.__file__),
            Path(events.__file__),NOISE/'check_executable_observer.py',ROOT/'tee/producer/src/startup.rs',ROOT/'tee/producer/src/lib.rs',
            ROOT/'tee/nitro/src/inference.rs',ROOT/'tee/nitro/local-validation.json',ROOT/'tee/Cargo.lock']
    return {'parents_sha256':{str(f.relative_to(ROOT)):h for f,h in parents().items()},
      'inputs_sha256':{str(f.resolve().relative_to(ROOT)):sha(f) for f in source},
      'staged_boundary':tree(b.parent),'staged_producer':tree(p.parent),'verified':counts,'semantic_controls':controls,'erased':run,
      'tools_sha256':{k:sha(v.parent/k) for k in ['verus','rust_verify','vstd.vir','z3']},
      'scope':'An affine honest-owner functionality submits to the concrete authenticated checkpoint producer. '
              'Its retained private reply can be released after the matching length-only dummy client operation has flushed its receipt. '
              'Trusted private address enrollment, directive timing, primitive contracts, release identity, native arithmetic and the two-world coupling remain external.'}

def run(w,v,weights):
    parents()
    b=stage_boundary(w);p=stage_model(w)
    counts=libraries(w,v,b)
    counts['producer_and_private_completion']=strict([*producer_flags(w,v),'--no-cheating',p],w)
    controls=semantic(w,v,b,p)
    live=runtime(w,b,p,weights)
    return report(v,b,p,counts,controls,live)

if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args.add_argument('--weights',type=Path,required=True,help='packed Qwen3-0.6B BF16 file matching tee/nitro/local-validation.json')
    a=args.parse_args()
    if not a.verus:args.error('source scripts/env.sh or supply --verus')
    if not a.weights.is_file():args.error('the packed BF16 file is required to reproduce the real model session')
    with tempfile.TemporaryDirectory(prefix='ideal-private-completion-') as temp:
        record=run(Path(temp),a.verus.resolve(),a.weights.resolve())
    print(json.dumps(record,indent=2,sort_keys=True))
