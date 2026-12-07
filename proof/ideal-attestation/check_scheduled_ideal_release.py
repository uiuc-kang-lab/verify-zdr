"""Verify causal, addressed public response lengths for the ideal dummy responder."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import sys
import tempfile

import check_ideal_private_completion as ideal
import check_application_identity as identity
import check_application_scheduler as scheduler
from check_executable_observer import capture, sha, strict

HERE,ROOT = ideal.HERE, ideal.ROOT
PARENT = HERE/'ideal_private_completion_evidence.json'
IMPL = HERE/'scheduled_ideal_release.rs'
HEADER = HERE/'scheduled_ideal_release_header.rs'
VECTORS = HERE/'scheduled_ideal_release_vectors.rs'

def stage(w):
    if sha(PARENT)!='abe0a8a3ce7312e1d4e8aebf29925ed482ce3244786643238d8c8db916e24a42':
        raise ValueError('changed private completion parent')
    parent=json.loads(PARENT.read_text())
    ideal.parents()
    for n,h in parent['inputs_sha256'].items():
        if sha(ROOT/n)!=h:raise ValueError('changed parent input '+n)
    b=ideal.stage_boundary(w);p=ideal.stage_model(w);s=identity.stage_identity(w)
    if ideal.tree(b.parent)!=parent['staged_boundary'] or ideal.tree(p.parent)!=parent['staged_producer']:
        raise ValueError('changed private completion staging')
    for name,signature,child in [
        ('query_driver.rs','impl Driver',''),('flight_history.rs','impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P>','driver'),
        ('first_read_pool.rs','impl<G:HandshakeOracle,P:PublicProjection> ReadPool<G,P>','history'),
        ('flight_sessions.rs','impl<G:HandshakeOracle,P:PublicProjection> Sessions<G,P>','readers'),
        (s.name,'impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply','sessions')]:
        body='self.'+child+'.assigned_context(attempt)' if child else (
            'if attempt>=self.attempts.slots.len(){None}else{Some(self.attempts.slots[attempt].owner)}')
        method="""pub fn assigned_context(&self,attempt:usize)->(ctx:Option<usize>)
            ensures ctx==if attempt<self.enrollment().contexts.len(){Some(self.enrollment().contexts[attempt as int])}else{None},
            {"""+body+'}'
        with s.with_name(name).open('a') as out:out.write('\nverus! { '+signature+' { '+method+' } }\n')
    text=HEADER.read_text().split('// @frame\n',1)[1]
    frame,text=text.split('// @lane\n');lane,source=text.split('// @scheduler\n')
    for path,extension in [(s.with_name('application_frame.rs'),frame),(s.with_name('application_lane.rs'),lane),(s,source)]:
        with path.open('a') as f:f.write('\n'+extension)
    base=p.with_name('ideal_private_completion.rs')
    anchor="impl<'a,K:Selection> Owner<'a,K>{\n    pub closed spec fn address"
    text=ideal.once(base.read_text(),anchor,"impl<'a,K:Selection> Owner<'a,K>{\n    pub fn registered_address(&self)->(a:(usize,usize)) ensures a==self.address(), {self.address}\n    pub closed spec fn address")
    base.write_text(text)
    shutil.copyfile(IMPL,p.with_name('scheduled_ideal_release.rs'))
    with p.open('a') as f:f.write('\npub mod scheduled_ideal_release;\n')
    return b,p,s

def sched_flags(w,v):
    return [v,'--crate-name','scheduled_source','--crate-type','lib','--triggers-mode','silent','--num-threads','3','--out-dir',w]

def prod_flags(w,v):
    return [*ideal.producer_flags(w,v),'--import',f'scheduled_source={w}/source.vir','--extern',f'scheduled_source={w}/libscheduled_source.rlib']

def positive(w,v,b,p,s):
    counts=ideal.libraries(w,v,b)
    counts['source_scheduler']=strict([*sched_flags(w,v),'--no-cheating','--compile','--export',w/'source.vir',s],w)
    counts['producer_and_projection']=strict([*prod_flags(w,v),'--no-cheating',p],w)
    return counts


def runtime(w,b,p,s,weights):
    selected=ideal.runtime_package(w,b,p)
    sf=s.parent/'Cargo.toml'
    vstd=ROOT/'.tools/verus-source/source/vstd'
    sf.write_text('[package]\nname="scheduled-source"\nversion="0.0.0"\nedition="2021"\n[lib]\npath="application_scheduler.rs"\n[dependencies]\nvstd={path='+json.dumps(str(vstd))+'}\n')
    dep='scheduled-source={path='+json.dumps(str(s.parent))+'}\n'
    for manifest in (p.parent.parent/'Cargo.toml',w/'Cargo.toml'):
        manifest.write_text(ideal.once(manifest.read_text(),'[dependencies]\n','[dependencies]\n'+dep))
    client=w/'client.rs';src=client.read_text().split('fn main(){')[0]
    # Replace only the parent's fixture orchestration; production proof paths above remain intact.
    src=ideal.once(src,'fn session(case:Case,length:usize,response_body:usize,model:&Checkpoint<Reader,Selected>,cache:&mut[u32])->Vec<u8>{',
                 "fn session<'r>(case:Case,length:usize,response_body:usize,model:&Checkpoint<Reader,Selected>,cache:&Mutex<Vec<u32>>,board:&Meta<'r>,seat:Seat<'r>,rx:mpsc::Receiver<Permit<'r>>,ready_tx:mpsc::Sender<usize>)->Vec<u8>{thread::scope(|scope|{")
    src=ideal.once(src,'    let (length_sender,length_receiver)=std::sync::mpsc::channel::<ideal::ResponseLength>();','')
    src=ideal.once(src,'let peer=thread::spawn(move||{','let peer=scope.spawn(move||{')
    src=ideal.once(src,'let public_len=if public_length_from_functionality{let n=length_receiver.recv().unwrap().bytes();assert_eq!(n,5);n}else{response_body};\n                dummy_epoch::answer(ready,&mut link,public_len).is_ok()',
        'let peer=board.lock().unwrap().bind(seat,ready);let permit=rx.recv().unwrap();\n                assert_eq!(permit.public_body(),response_body);peer.answer(permit,&mut link).is_ok()')
    src=ideal.once(src,'let owner_address=(71usize,5usize);','let owner_address=seat.address();')
    src=ideal.once(src,'let (pending,length)=owner.submit(model,private_id,&body,cache,buffers,||false).unwrap();',
                        'let (pending,length)=schedule::Private::submit(seat,owner,model,private_id,&body,&mut cache.lock().unwrap(),buffers,||false).unwrap();')
    src=ideal.once(src,'if positive{length_sender.send(pending.response_length()).unwrap();}','ready_tx.send(seat.row()).unwrap();')
    src=ideal.once(src,'let answer=ideal::complete::<_,_,ReceiptHash,_,_>(wire,&mut client,length,pending);',
                        'let answer=wire.exchange(&mut client,length).map(|flushed|pending.finish(flushed));')
    src=src.rstrip();assert src.endswith('response\n}')
    src=src[:-1]+'})}\n'+VECTORS.read_text()
    source_setup=(ideal.NOISE/'application_scheduler_vectors.rs').read_text().split('fn requests() {')[0].replace('application_scheduler::','scheduled_source::')
    # The recorder publishes distinct, predetermined reference response records. It supplies no ideal private answer.
    header_vectors=(HERE/'scheduled_ideal_release_header_vectors.rs').read_text()
    configure=header_vectors.split('fn main(){')[0].replace('fn setup_responses()->Machine','pub(crate) fn configured_responses()->Machine')
    configure=ideal.once(configure,'[(1,0,10),(0,1,15)]','[(1,0,15),(0,1,10)]')
    # Public helper types are required only for the inferred return type of configured_responses.
    for typ in ('Recorder','Identity','TestDigest'):
        source_setup=source_setup.replace('struct '+typ,'pub(crate) struct '+typ)
    src+='\nmod public_source {\n'+source_setup+configure+'\n}\n'
    client.write_text(src)
    cmd=['cargo','build','--offline','--release','--bin','ideal-client-vectors','--target-dir',w/'target']
    capture(cmd,w)
    packages=ideal.dummy.server.registry(w/'Cargo.lock')
    if not packages or not packages<=ideal.dummy.server.registry(ROOT/'tee/Cargo.lock'):raise ValueError('unlocked dependency')
    env=os.environ|{'RUST_MIN_STACK':'16777216'}
    r=ideal.dummy.subprocess.run([w/'target/release/ideal-client-vectors',weights],cwd=w,env=env,text=True,capture_output=True,timeout=1800)
    marker='two concurrent Noise sessions, same private request ID, two addressed private answers, both public frames and receipts checked; no release before each fourth header byte, wrong-worker cancellation and repeat issuance rejected'
    if r.returncode or r.stdout.splitlines()!=['selected private record 02747275652d4944210048656c6c6f',marker]:
        raise ValueError('runtime result '+str(r.returncode)+' '+r.stdout+r.stderr)
    bin_name='header-vectors'
    manifest=w/'Cargo.toml'
    with manifest.open('a') as f:f.write('\n[[bin]]\nname="header-vectors"\npath="headers.rs"\n')
    original=(ideal.NOISE/'application_scheduler_vectors.rs').read_text().split('fn requests() {')[0]
    vector=HERE/'scheduled_ideal_release_header_vectors.rs'
    (w/'headers.rs').write_text(original.replace('application_scheduler::','scheduled_source::')+vector.read_text())
    capture(['cargo','build','--offline','--release','--bin',bin_name,'--target-dir',w/'target'],w)
    _,headers=capture([w/'target/release'/bin_name],w)
    if not headers.startswith('two interleaved source response writers:'):raise ValueError('header fixture failed '+headers)
    compile_fail={
        'held private length is inaccessible':("fn bad<'r,'a>(p:schedule::Private<'r,'a,Reader,Selected>){let _=p.saved;}",'E0616'),
        'public permit cannot expose the private record':("fn bad(p:schedule::Permit<'_>){let _=p.record;}",'E0609'),
        'permit cannot be replayed':("fn bad<'r>(p:schedule::Permit<'r>){drop(p);drop(p);}",'E0382'),
        'cannot rebind a foreign board seat':("fn bad<'x,'y>(b:&mut Board<'x>,s:Seat<'y>){let _=b.cancel(s,3);}",'lifetime may not live long enough'),
    }
    errors={}
    for name,(addition,error) in compile_fail.items():
        client.write_text(src+'\n'+addition+'\n')
        try:rc,log=capture(cmd,w,ok=False)
        finally:client.write_text(src)
        if not rc or error not in log:raise ValueError('compile control '+name+'\n'+log)
        errors[name]=error
    return {'coverage':marker,'source_headers':headers.strip(),'compile_controls':errors,'true_success_record':'02747275652d4944210048656c6c6f','public_body_lengths':[5,0],'registered_packages':len(packages),'selected_sha256':selected}

def mutations(w,v,p,s):
    impl=p.with_name('scheduled_ideal_release.rs')
    cases=[
        (impl,'cancel','cancel using another worker identifier','if r.worker!=worker || !matches!(r.state,State::Waiting)','if !matches!(r.state,State::Waiting)'),
        (impl,'enroll','register under a different scheduler context','board.register(attempt,ctx,worker)','board.register(attempt,0,worker)'),
        (impl,'header','attribute a public header to another epoch','if epoch!=seat.owner.1 ||','if false ||'),
        (impl,'header','return the tag and envelope as body bytes','seat,body:n-26','seat,body:n'),
        (impl,'register','reuse a physical worker in another seat','row.worker==worker || row.owner.0==attempt','row.owner.0==attempt'),
        (impl,'header','issue again after an earlier public release','matches!(r.state,State::Issued|State::Stopped)','matches!(r.state,State::Stopped)'),
        (impl,'answer','pass an unrelated length into Noise','dummy_epoch::answer(self.ready,io,permit.body)','dummy_epoch::answer(self.ready,io,0)'),
        (s,'write_with_header','release from a different context','self.current_response_header(id)','self.current_response_header(0)'),
    ]
    out={}
    for path,func,name,old,new in cases:
        original=path.read_text()
        path.write_text(ideal.once(original,old,new))
        try:
            flags=[*prod_flags(w,v),'--verify-only-module','scheduled_ideal_release','--verify-function','*'+func,p] if path==impl else [
                *sched_flags(w,v),'--verify-root','--verify-function','*'+func,s]
            rc,log=capture(flags,w,ok=False)
        finally:path.write_text(original)
        reasons=re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed|possible arithmetic underflow/overflow|invariant not satisfied[^\n]*)',log,re.M)
        if not rc or not reasons or path.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'rlimit|timed? ?out|resource limit|error\[E',log,re.I):
            raise ValueError('missing semantic failure '+name+'\n'+log)
        out[name]=sorted(set(reasons))
    return out

def run(w,v,weights):
    b,p,s=stage(w)
    prior=json.loads(PARENT.read_text())
    for name,h in prior['tools_sha256'].items():
        if sha(v.parent/name)!=h:raise ValueError('changed proof tool')
    counts=positive(w,v,b,p,s)
    controls=mutations(w,v,p,s)
    live=runtime(w,b,p,s,weights)
    return report(b,p,s,counts,controls,live)

def report(b,p,s,counts,controls,live):
    prior=json.loads(PARENT.read_text())
    files=[Path(__file__),Path(ideal.__file__),Path(scheduler.__file__),Path(identity.__file__),ideal.NOISE/"application_identity.patch",IMPL,HEADER,VECTORS,
           HERE/'scheduled_ideal_release_header_vectors.rs',ideal.NOISE/'application_scheduler_vectors.rs',
           ideal.NOISE/'application_scheduler.rs',ideal.NOISE/'application_lane.rs',ideal.NOISE/'application_frame.rs',
           ROOT/'tee/boundary/src/offer.rs',HERE/'dummy_epoch.rs.in',HERE/'ideal_private_completion.rs',
           ROOT/'tee/nitro/local-validation.json',ROOT/'tee/Cargo.lock']
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):sha(PARENT)},
            'inputs_sha256':{str(f.resolve().relative_to(ROOT)):sha(f) for f in files},
            'staged_producer':ideal.tree(p.parent),'staged_scheduler':ideal.tree(s.parent),
            'tools_sha256':prior['tools_sha256'],'verified':counts,'semantic_controls':controls,'erased':live,
            'scope':'Public lengths come from the actual accepted fourth byte of each registered source response header. Earlier header prefixes, physical enrollment, projection availability in the ideal world, source and ideal pairing, and the joint deployment law remain separate obligations.'}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--weights',type=Path,required=True)
    args=parser.parse_args()
    if not args.verus or not args.weights.is_file():parser.error('supply the pinned Verus and packed BF16 checkpoint')
    with tempfile.TemporaryDirectory(prefix='scheduled-ideal-release-') as d:
        answer=run(Path(d),args.verus.resolve(),args.weights.resolve())
    print(json.dumps(answer,indent=2,sort_keys=True))
