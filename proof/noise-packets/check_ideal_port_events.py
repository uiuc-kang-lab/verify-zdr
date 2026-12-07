"""Replay private ideal-event accounting and production handler specialization."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_private_ports as ports
from check_executable_observer import capture,sha,strict
HERE,ROOT=ports.HERE,ports.ROOT
PRIOR=HERE/'private_ports_evidence.json'
ARTICLE=HERE/'ideal_port_events.rs'
DELIVERY=HERE/'ideal_port_events_delivery.rs'


def once(src,old,new):
    if src.count(old)!=1: raise ValueError('changed source anchor '+old)
    return src.replace(old,new)


def extend(s):
    text=s.read_text()
    pos=text.index('    &&& current.same_owner(&previous)',text.index('pub open spec fn effects'))
    text=text[:pos]+'''    &&& event is SendRecord && previous.stage()==Stage::RequestInput && current.stage()==Stage::Writing(Phase::Request)
             ==> before!=after
'''+text[pos:]
    marker='pub fn request(&mut self,body:&[u8])->(o:Outcome)'
    a=text.index('ensures ',text.index(marker))+8
    clause='''old(self).position(Side::Client)==Position::Application(Stage::RequestInput) &&
            final(self).position(Side::Client)==Position::Application(Stage::Writing(application_frame::Phase::Request))
            ==> old(self).applications()!=final(self).applications(), '''
    text=text[:a]+clause+text[a:]
    text=once(text,'(SharedOp::Request(body),SharedOutcome::Request(_))=>{','''(SharedOp::Request(body),SharedOutcome::Request(_))=>{
            &&& prior.position(Side::Client)==Position::Application(Stage::RequestInput) &&
               next.position(Side::Client)==Position::Application(Stage::Writing(application_frame::Phase::Request))
               ==> prior.applications()!=next.applications()''')
    s.write_text(text)
    m=s.with_name('private_ports.rs')
    cap='&&& final(hub).view().at(k).endpoint().producer()==handler'
    m.write_text(once(m.read_text(),cap,cap+'\n                    &&& final(hub).view().at(k).request_limit()==mr')+
                 '\npub mod ideal_port_events;\n')
    dst=s.parent/'private_ports';dst.mkdir()
    (dst/'ideal_port_events.rs').write_text(ARTICLE.read_text()+DELIVERY.read_text())


def stage(work):
    r=json.loads(PRIOR.read_bytes())
    if sha(PRIOR)!='c8bf985d8c269602927d48968755ca129a1b533ea253c7316e4176aff9018c88':raise ValueError('different scoped port evidence')
    for name,h in r['input_sha256'].items():
        if sha(ROOT/name)!=h:raise ValueError('different port predecessor '+name)
    b,s=ports.stage(work)
    if {p.name:sha(p) for p in s.parent.glob('*.rs')}!=r['scheduler_sources']:raise ValueError('different scoped scheduler')
    extend(s)
    return b,s


def fixture():
    common=(HERE/'resident_admission_vectors.rs').read_text().split('fn transfer(',1)[0]
    previous=(HERE/'shared_conversations_vectors.rs').read_text()
    handler=previous[previous.index('struct Personal'):previous.index('type Shared=')]
    helpers=previous[previous.index('fn send_piece('):previous.index('fn run(fail_one:')].replace('&mut Shared',"&mut PortHub<'_>")
    return common+handler+(HERE/'ideal_port_events_vectors.rs').read_text().replace('// PUBLIC_HELPERS',helpers)


def erased(work,verus,b,s):
    from check_flight_history import dependencies
    f=work/'erased';f.mkdir()
    lookup=['-L',f'dependency={verus.parent}','-L',f'dependency={f}']
    def lib(name,src,*args):
        capture(['rustc','--edition=2021','--crate-name',name,'--crate-type','rlib','--out-dir',f,*lookup,
                 '--extern',f'vstd={verus.parent}/libvstd.rlib',*args,src],f)
        return ['--extern',f'{name}={f}/lib{name}.rlib']
    boundary=lib('confined_boundary',b)
    dummy=lib('length_dummy',HERE/'length_dummy.rs',*boundary)
    scheduler=lib('application_scheduler',s,*boundary)
    for n in ('noise','memory'):shutil.copyfile(ROOT/f'tee/src/{n}.rs',f/f'{n}.rs')
    source=(HERE/'snow_traffic.rs').read_text().replace('fn seed(role:', 'pub(crate) fn seed(role:')
    eight='let prologue = u64::try_from(call.context).unwrap().to_be_bytes();'
    if source.count(eight)!=2:raise ValueError('changed game binding')
    (f/'snow_traffic.rs').write_text(source.replace(eight,'let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());'))
    lock=ROOT/'tee/Cargo.lock'
    (f/'Cargo.toml').write_text(f"""
[package]
name="ideal-port-events"
version="0.1.0"
edition="2021"
[[bin]]
name="ideal-port-events"
path="main.rs"
[dependencies]
curve25519-dalek={{version="=4.1.3",default-features=false}}
sha2="=0.10.9"
zeroize="=1.8.2"
snow={{path={json.dumps(str(ROOT/"tee/vendor/snow"))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}}
""")
    shutil.copyfile(lock,f/'Cargo.lock');(f/'main.rs').write_text(fixture())
    capture(['cargo','metadata','--offline','--format-version=1'],f)
    packages=dependencies(f/'Cargo.lock')
    if not packages or not packages<=dependencies(lock): raise ValueError('unqualified dependencies')
    capture(['cargo','rustc','--quiet','--release','--locked','--offline','--bin','ideal-port-events','--',
             *lookup,*boundary,*dummy,*scheduler],f)
    log=capture([f/'target/release/ideal-port-events'],f)[1].strip()
    expected='five two-owner schedules; stopped after connect, submit and failed flush; three handler-qualified returns; one authenticated but unmatched response'
    if log!=expected:raise ValueError('missing qualified/unmatched test coverage')
    return {'coverage':log,'registry_packages':len(packages)}


def flags(work,verus):
    return [verus,'--crate-type','lib','--crate-name','event_scheduler','--num-threads','4','--triggers-mode','silent','--out-dir',work,
            '--import',f'confined_boundary={work}/boundary.vir','--extern',f'confined_boundary={work}/libconfined_boundary.rlib']


def producer_stage(work,verus):
    root=work/'production-producer'
    shutil.copytree(ROOT/'tee/producer/src',root)
    with (root/'lib.rs').open('a') as f:f.write((HERE/'ideal_port_events_model.rs').read_text())
    args=[verus,'--crate-type','lib','--crate-name','confined_producer','--no-cheating','--num-threads','2','--triggers-mode','silent',
          '-L',f'dependency={work}','--out-dir',work]
    for name,vir in [('tokenizer_std_specs','std'),('confined_inference','inference'),('confined_boundary','boundary'),('event_scheduler','events')]:
        args+=['--import',f'{name}={work}/{vir}.vir','--extern',f'{name}={work}/lib{name}.rlib']
    return strict([*args,root/'lib.rs'],work)


def model_export(work,verus):
    base=[verus,'--crate-type','lib','--num-threads','2','--rlimit','60','--triggers-mode','silent','--out-dir',work,'--compile']
    s=strict([*base,'--crate-name','tokenizer_std_specs','--export',work/'std.vir',ROOT/'proof/stdlib/src/lib.rs'],work)
    i=strict([*base,'--crate-name','confined_inference','--no-cheating','--cfg','feature="decoder"','--cfg','feature="tokenizer"',
             '--export',work/'inference.vir','--import',f'tokenizer_std_specs={work}/std.vir','--extern',f'tokenizer_std_specs={work}/libtokenizer_std_specs.rlib',ROOT/'src/lib.rs'],work)
    return {'tokenizer_std_specs':s,'production_inference':i}


def negatives(work,s,base):
    module=s.parent/'private_ports/ideal_port_events.rs'
    t=module.read_text()
    changes={
        'admit without registering Connect':('connect','self.events=Ghost(self.events@.push(ev));','self.events=Ghost(self.events@);'),
        'accept a true return despite no queued ciphertext':('submit',' || !matches!(ledger.position(&self.port.grant),\n                Some(Position::Application(Stage::Writing(application_frame::Phase::Request))))',''),
        'retain different submitted bytes':('submit','copy.extend_from_slice(body);','copy.extend_from_slice(&[]);'),
        'ignore the invoked handler request':('selected',' || !policy::same_bytes(&self.input,body)',''),
        'promote validated wire data without handler match':('deliver','if !selected{self.state','if false{self.state'),
        'omit terminal state after recording Complete':('deliver','self.state=Local::Completed;',''),
    }
    out={}
    for name,(method,old,new) in changes.items():
        module.write_text(once(t,old,new))
        try: rc,log=capture([*base,'--verify-only-module','private_ports::ideal_port_events','--verify-function','*'+method,s],work,ok=False)
        finally: module.write_text(t)
        reasons=sorted(set(re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)\n'
                    r'\s*--> [^\n]*ideal_port_events\.rs:\d+:',log,re.M)))
        if not rc or not reasons or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'timed? ?out|rlimit|resource limit|error\[E',log,re.I):
            raise ValueError('missing proof failure for '+name+'\n'+log)
        out[name]=reasons
    return out


def report(verus,b,s,counts,vectors,controls):
    inputs=[Path(__file__),Path(ports.__file__),PRIOR,ARTICLE,DELIVERY,HERE/'ideal_port_events_model.rs',HERE/'ideal_port_events_vectors.rs',
            HERE/'snow_traffic.rs',HERE/'shared_conversations_vectors.rs',HERE/'resident_admission_vectors.rs',HERE/'check_executable_observer.py',
            HERE/'check_flight_history.py',ROOT/'tee/src/noise.rs',ROOT/'tee/src/memory.rs',ROOT/'tee/Cargo.lock',ROOT/'proof/stdlib/src/lib.rs',
            *sorted((ROOT/'src').rglob('*.rs')),*sorted((ROOT/'tee/producer/src').rglob('*.rs')),*sorted((ROOT/'models/tokenizer').rglob('*.bin'))]
    return {'verified':counts,'erased':vectors,'semantic_controls':controls,'inputs_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in inputs},
            'staged_boundary':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'staged_scheduler':{str(p.relative_to(s.parent)):sha(p) for p in sorted(s.parent.rglob('*.rs'))},
            'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


def run(work,v):
    b,s=stage(work)
    counts=model_export(work,v)
    counts['boundary']=strict([v,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating','--compile','--export',work/'boundary.vir',
                               '--out-dir',work,'--num-threads','4','--triggers-mode','silent',b],work)
    base=flags(work,v)
    counts['scheduler']=strict([*base,'--no-cheating','--compile','--export',work/'events.vir',s],work)
    counts['producer_and_specialization']=producer_stage(work,v)
    return report(v,b,s,counts,erased(work,v,b,s),negatives(work,s,base))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory() as tmp:result=run(Path(tmp),a.verus.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
