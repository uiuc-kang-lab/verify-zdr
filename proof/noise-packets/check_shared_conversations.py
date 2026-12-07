"""Verify lossless switching of private resident owners on one scheduler and game."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_resident_admission as resident
from check_executable_observer import capture, sha, strict

HERE, ROOT = resident.HERE,resident.ROOT
PRIOR = HERE/'resident_admission_evidence.json'
ARTICLE = HERE/'shared_conversations.rs'
OPS = HERE/'shared_conversations_ops.rs'


def stage(work):
    receipt=json.loads(PRIOR.read_bytes())
    if sha(PRIOR)!='dc3f32405ebca6c12702415a2ed5f7443e0f32e569b2ad7094e88ad5e164bfb5':
        raise ValueError('different resident admission authority')
    for name,digest in receipt['inputs_sha256'].items():
        if sha(ROOT/name)!=digest:
            raise ValueError('different admission input: '+name)
    b,s=resident.stage(work)
    if {str(p.relative_to(b.parent)):sha(p) for p in b.parent.rglob('*.rs')} != receipt['compiled_sources']:
        raise ValueError('different verified production boundary')
    if {p.name:sha(p) for p in s.parent.glob('*.rs')} != receipt['scheduler_sources']:
        raise ValueError('different admitted scheduler')
    extend(s)
    return b,s


def extend(s):
    text=s.read_text()
    # Specialize the equivalent frame predicate by side before quantifying
    # over seats so foreign-lane witnesses have direct SMT triggers.
    formula=text.index('        let current = if side == Side::Client',text.index('pub closed spec fn preserves_peers'))
    end=text.index('\n    }',formula)
    text=text[:formula]+"""        if side==Side::Client {
            self.services==old.services && self.clients.seats.len()==old.clients.seats.len()
                && forall|i:int| 0<=i<self.clients.seats.len() && i!=id ==> #[trigger] self.clients.seats@[i]==old.clients.seats@[i]
        } else {
            self.clients==old.clients && self.services.seats.len()==old.services.seats.len()
                && forall|i:int| 0<=i<self.services.seats.len() && i!=id ==> #[trigger] self.services.seats@[i]==old.services.seats@[i]
        }"""+text[end:]
    def add(anchor,post,where=None):
        nonlocal text
        index=text.index(anchor,text.index(where) if where else 0)
        pos=text.index('ensures ',index)+8
        text=text[:pos]+post+',\n            '+text[pos:]
    add('pub fn own(scheduler:', 's.machine()==scheduler')
    text=resident.once(text,'                &&& p.valid() && !p.released() && p.pending().is_none()',
           '                &&& p.shared_scheduler()==s && p.endpoint().producer()==handler\n                &&& p.valid() && !p.released() && p.pending().is_none()')
    add('fn consume_request(', 'final(self).preserves_peers(old(self),Side::Server,ctx),final(self).continued(old(self))')
    add('pub fn serve<T:Transport', 'final(self).machine().preserves_peers(&old(self).machine(),Side::Server,old(endpoint).id()),final(self).machine().continued(&old(self).machine())')
    base='pub struct ProtectedConversation<'
    for method,side,index in [
            ('pub fn wire(&mut self,side:', 'side','if side==Side::Client {old(self).attempt_id()} else {old(self).endpoint().id()}'),
            ('pub fn observed_wire(&mut self,side:', 'side','if side==Side::Client {old(self).attempt_id()} else {old(self).endpoint().id()}'),
            ('pub fn request(&mut self,body:', 'Side::Client','old(self).attempt_id()'),
            ('pub fn serve(&mut self,mode:', 'Side::Server','old(self).endpoint().id()'),
            ('pub fn finish(&mut self)', 'Side::Client','old(self).attempt_id()')]:
        add(method, f'final(self).same_identity(old(self)),final(self).shared_scheduler().continued(&old(self).shared_scheduler()),\n'
            f'            final(self).shared_scheduler().preserves_peers(&old(self).shared_scheduler(),{side},{index})',base)
    text=resident.once(text,'        let ghost received=self.applications();','        let ghost after_open=self.machine();\n        let ghost received=self.applications();')
    text=resident.once(text,'        self.inner.step(Side::Server,ctx,event);','''        self.inner.step(Side::Server,ctx,event);
        assert forall|i:int| 0<=i<self.inner.services.seats.len() && i!=ctx implies
            #[trigger] self.inner.services.seats@[i]==old(self).machine().services.seats@[i] by {
            assert(self.inner.services.seats@[i]==after_open.services.seats@[i]);
            assert(after_open.services.seats@[i]==old(self).machine().services.seats@[i]);
        }''')
    s.write_text(text+ARTICLE.read_text()+OPS.read_text())


def runtime(work,verus,boundary,scheduler):
    from check_flight_history import dependencies
    folder=work/'shared-erased'
    folder.mkdir()
    lookup=['-L',f'dependency={verus.parent}','-L',f'dependency={folder}']
    def lib(name,source,*dll):
        capture(['rustc','--edition=2021','--crate-name',name,'--crate-type','rlib','--out-dir',folder,
                 *lookup,'--extern',f'vstd={verus.parent}/libvstd.rlib',*dll,source],folder)
        return ['--extern',f'{name}={folder}/lib{name}.rlib']
    boundary_lib=lib('confined_boundary',boundary)
    game_lib=lib('length_dummy',HERE/'length_dummy.rs',*boundary_lib)
    network=lib('application_scheduler',scheduler,*boundary_lib)
    for name in ('noise','memory'):
        shutil.copyfile(ROOT/f'tee/src/{name}.rs',folder/f'{name}.rs')
    harness=(HERE/'snow_traffic.rs').read_text().replace('fn seed(role:', 'pub(crate) fn seed(role:')
    eight='let prologue = u64::try_from(call.context).unwrap().to_be_bytes();'
    if harness.count(eight)!=2: raise ValueError('unexpected public game prologue')
    (folder/'snow_traffic.rs').write_text(harness.replace(eight,'let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());'))
    bootstrap=(HERE/'resident_admission_vectors.rs').read_text().split('fn transfer(',1)[0]
    (folder/'main.rs').write_text(bootstrap+(HERE/'shared_conversations_vectors.rs').read_text())
    (folder/'Cargo.toml').write_text(f"""
[package]
name="shared-conversations"
version="0.1.0"
edition="2021"
[[bin]]
name="shared-conversations"
path="main.rs"
[dependencies]
curve25519-dalek={{version="=4.1.3",default-features=false}}
sha2="=0.10.9"
zeroize="=1.8.2"
snow={{path={json.dumps(str(ROOT/"tee/vendor/snow"))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}}
""")
    lock=ROOT/'tee/Cargo.lock'
    shutil.copyfile(lock,folder/'Cargo.lock')
    capture(['cargo','metadata','--offline','--format-version=1'],folder)
    packages=dependencies(folder/'Cargo.lock')
    if not packages or not packages<=dependencies(lock): raise ValueError('unqualified Cargo dependency')
    capture(['cargo','rustc','--quiet','--release','--locked','--offline','--bin','shared-conversations',
             '--',*lookup,*boundary_lib,*game_lib,*network],folder)
    log=capture([folder/'target/release/shared-conversations'],folder)[1].strip()
    expected='two shared schedulers, four admitted private rows, three one-shot deliveries, one failed receipt flush'
    if log!=expected: raise ValueError('missing shared-scheduler case: '+log)
    return {'coverage':log,'registry_packages':len(packages),'game_harness_sha256':sha(folder/'snow_traffic.rs'),
            'erased_public_boundaries':privacy(folder,verus)}


def privacy(folder,verus):
    main=folder/'main.rs'
    text=main.read_text()
    anchor='    let mut v=Shared::new(m);'
    flags=['cargo','rustc','--quiet','--release','--locked','--offline','--bin','shared-conversations','--',
           '-L',f'dependency={verus.parent}','-L',f'dependency={folder}']
    for name in ('confined_boundary','length_dummy','application_scheduler'):
        flags+=['--extern',f'{name}={folder}/lib{name}.rlib']
    out={}
    for name,extra,reason in [
            ('no private delivery from public view','let _=v.public(0).deliver(1);','error[E0599]'),
            ('cannot retarget the public borrow','v.public(0).index=1;','error[E0616]'),
            ('cannot obtain the private collection','let _=v.public(0).all.deliver(1);','error[E0616]')]:
        main.write_text(resident.once(text,anchor,anchor+'\n    '+extra))
        try:
            rc,log=capture(flags,folder,ok=False)
        finally:
            main.write_text(text)
        if not rc or re.findall(r'^error\[E\d+\]',log,re.M)!=[reason] or extra not in log:
            raise ValueError('wrong erased public API rejection for '+name+'\n'+log)
        out[name]=reason
    return out


def negatives(work,scheduler,flags):
    changes={
        'skip occupied service context':('free','self.rows[i].attempt==a || self.rows[i].context==c','self.rows[i].attempt==a'),
        'restore selected body to slot zero':('apply','entry.private=Some(new_row);\n        let ghost new_entry=entry;\n        self.rows.set_and_swap(k,&mut entry);',
                 'entry.private=Some(new_row);\n        let ghost new_entry=entry;\n        self.rows.set_and_swap(0,&mut entry);'),
        'deliver before receipt flush':('deliver','Some(p) if p.released=>{},_=>return None','Some(_)=>{},_=>return None'),
        'change private request body':('apply','SharedOutcome::Request(conv.request(body))','SharedOutcome::Request(conv.request(&[]))'),
    }
    text=scheduler.read_text()
    start=text[:text.index('pub struct Parked<')].count('\n')+1
    rejected={}
    for name,(method,old,new) in changes.items():
        scheduler.write_text(resident.once(text,old,new))
        try:
            rc,log=capture([*flags,'--verify-root','--verify-function','*'+method,scheduler],work,ok=False)
        finally:
            scheduler.write_text(text)
        diagnostics=re.findall(r'^error: (precondition not satisfied|postcondition not satisfied|assertion failed|invariant not satisfied[^\n]*)\n'
                r'\s*--> [^\n]*application_scheduler\.rs:(\d+):',log,re.M)
        reasons=sorted({kind for kind,line in diagnostics if int(line)>=start})
        if (not rc or not reasons or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|timed? ?out|rlimit|resource limit',log,re.I)):
            raise ValueError('missing semantic failure: '+name+'\n'+log)
        rejected[name]=reasons
    return rejected


def finish(work,verus,b,s,build,boundary_count):
    base=[verus,'--crate-type','lib','--crate-name','shared','--triggers-mode','silent','--num-threads','4','--out-dir',build,
          '--import',f'confined_boundary={build}/boundary.vir','--extern',f'confined_boundary={build}/libconfined_boundary.rlib']
    scheduler_count=strict([*base,'--no-cheating',s],work)
    runtime_report=runtime(work,verus,b,s)
    rejected=negatives(work,s,base)
    inputs=[Path(__file__),Path(resident.__file__),ARTICLE,OPS,PRIOR,HERE/'shared_conversations_vectors.rs',
            HERE/'resident_admission_vectors.rs',HERE/'snow_traffic.rs',ROOT/'tee/src/noise.rs',ROOT/'tee/src/memory.rs',
            ROOT/'tee/Cargo.lock',HERE/'check_executable_observer.py',HERE/'check_flight_history.py']
    return {'verified_production_boundary':boundary_count,'verified_shared_scheduler':scheduler_count,
            'runtime':runtime_report,'semantic_controls':rejected,
            'input_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in inputs},
            'scheduler_sources':{p.name:sha(p) for p in sorted(s.parent.glob('*.rs'))},
            'production_sources':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


def run(work,verus):
    b,s=stage(work)
    build=work/'verified'
    build.mkdir()
    count=strict([verus,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating','--compile','--export',
                  build/'boundary.vir','--out-dir',build,'--triggers-mode','silent','--num-threads','4',b],work)
    return finish(work,verus,b,s,build,count)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory() as tmp:
        evidence=run(Path(tmp),args.verus.resolve())
    print(json.dumps(evidence,indent=2,sort_keys=True))
