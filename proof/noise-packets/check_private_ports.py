"""Verify admitted private row capabilities and exercise their safe Rust generative scope."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_shared_conversations as shared
from check_executable_observer import capture, sha, strict

HERE, ROOT = shared.HERE,shared.ROOT
PRIOR = HERE/'shared_conversations_evidence.json'
MODULE = HERE/'private_ports.rs'


def extend(s):
    with s.open('a') as output:
        output.write('\npub mod private_ports;\n')
    shutil.copyfile(MODULE,s.parent/'private_ports.rs')


def stage(work):
    receipt=json.loads(PRIOR.read_bytes())
    if sha(PRIOR)!='e321c68886a1cc3f60c0fd184da6c8e9e4f907c136330a4594a87310ad330482':
        raise ValueError('different shared owner authority')
    for name,digest in receipt['input_sha256'].items():
        if sha(ROOT/name)!=digest: raise ValueError('different shared predecessor: '+name)
    b,s=shared.stage(work)
    if {str(x.relative_to(b.parent)):sha(x) for x in b.parent.rglob('*.rs')}!=receipt['production_sources']:
        raise ValueError('different production boundary')
    if {x.name:sha(x) for x in s.parent.glob('*.rs')}!=receipt['scheduler_sources']:
        raise ValueError('different verified shared scheduler')
    extend(s)
    return b,s


def fixture():
    common=(HERE/'resident_admission_vectors.rs').read_text().split('fn transfer(',1)[0]
    previous=(HERE/'shared_conversations_vectors.rs').read_text()
    handler=previous[previous.index('struct Personal'):previous.index('type Shared=')]
    helpers=previous[previous.index('fn send_piece('):previous.index('fn run(fail_one:')]
    helpers=helpers.replace('&mut Shared','&mut PortHub<\'_>')
    return common+handler+(HERE/'private_ports_vectors.rs').read_text().replace('// PUBLIC_HELPERS',helpers)


def runtime(work,verus,boundary,scheduler):
    from check_flight_history import dependencies
    f=work/'ordinary'
    f.mkdir()
    lookup=['-L',f'dependency={verus.parent}','-L',f'dependency={f}']
    def library(name,src,*deps):
        capture(['rustc','--edition=2021','--crate-name',name,'--crate-type','rlib','--out-dir',f,
                 *lookup,'--extern',f'vstd={verus.parent}/libvstd.rlib',*deps,src],f)
        return ['--extern',f'{name}={f}/lib{name}.rlib']
    b=library('confined_boundary',boundary)
    game=library('length_dummy',HERE/'length_dummy.rs',*b)
    sched=library('application_scheduler',scheduler,*b)
    for n in ('noise','memory'): shutil.copyfile(ROOT/f'tee/src/{n}.rs',f/f'{n}.rs')
    harness=(HERE/'snow_traffic.rs').read_text().replace('fn seed(role:', 'pub(crate) fn seed(role:')
    eight='let prologue = u64::try_from(call.context).unwrap().to_be_bytes();'
    if harness.count(eight)!=2: raise ValueError('different public game setup')
    (f/'snow_traffic.rs').write_text(harness.replace(eight,'let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());'))
    lock=ROOT/'tee/Cargo.lock'
    (f/'Cargo.toml').write_text(f"""
[package]
name="private-ports"
version="0.1.0"
edition="2021"
[[bin]]
name="private-ports"
path="main.rs"
[dependencies]
curve25519-dalek={{version="=4.1.3",default-features=false}}
sha2="=0.10.9"
zeroize="=1.8.2"
snow={{path={json.dumps(str(ROOT/"tee/vendor/snow"))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}}
""")
    shutil.copyfile(lock,f/'Cargo.lock')
    capture(['cargo','metadata','--offline','--format-version=1'],f)
    pkgs=dependencies(f/'Cargo.lock')
    if not pkgs or not pkgs<=dependencies(lock): raise ValueError('unapproved registry inputs')
    flags=['cargo','rustc','--quiet','--release','--locked','--offline','--bin','private-ports','--',*lookup,*b,*game,*sched]
    main=f/'main.rs'
    text=fixture()
    main.write_text(text)
    capture(flags,f)
    log=capture([f/'target/release/private-ports'],f)[1].strip()
    if log!='three admitted private clients in two nested scopes, swapped live handles, two distinct flush-gated deliveries':
        raise ValueError('incomplete client port schedule')
    return {'count_registry_packages':len(pkgs),'coverage':log,'rust_type_controls':type_controls(f,flags,main,text)}


def type_controls(work,flags,main,text):
    same='// SAME_INSTANCE_CONTROL'
    inner='// NESTED_CONTROL'
    module='// MODULE_CONTROL'
    checks={
        'outer client on inner identical row':(inner,'let _=alice.deliver(&mut other);','E0521'),
        'inner client on outer identical row':(inner,'let _=inner.client.deliver(&mut hub);','E0521'),
        'outer registrar on inner hub':(inner,'let _=registrar.admit(&mut other,&mut inner_pool,0,1,Personal(27),ids[1],32,8);','E0521'),
        'inner service on outer hub':(inner,'inner.service.serve(&mut hub,ReleaseMode::Record);','E0521'),
        'one factory cannot bind two hubs':(same,"let _: (PortHub<'_>,_)=factory.bind(bootstrap(&mut Pool::new(),&[1,0],false));",'E0382'),
        'cannot choose foreign row at delivery':(same,'let _=alice.deliver(&mut hub,wire_b);','E0061'),
        'cannot replace private binding':(same,'alice.grant=bob.grant;','E0616'),
        'client cannot act as service':(same,'alice.serve(&mut hub,ReleaseMode::Record);','E0599'),
        'service cannot act as client':(same,'let _=serve_b.deliver(&mut hub);','E0599'),
        'wire cannot issue private command':(same,'let _=hub.public(wire_a).deliver(&mut hub);','E0599'),
        'cannot extract the shared owner':(same,'let _=hub.store.deliver(wire_b);','E0616'),
        'client lifetime cannot be shortened':(module,"fn shorten<'long:'short,'short>(p:ClientPort<'long>)->ClientPort<'short>{p}",'lifetime may not live long enough'),
        'hub lifetime cannot be shortened':(module,"fn shorten<'long:'short,'short>(h:PortHub<'long>)->PortHub<'short>{h}",'lifetime may not live long enough'),
        'factory cannot escape generative scope':(module,'fn escape(){let _=with_private_ports(|factory|factory);}','lifetime may not live long enough'),
    }
    rejected={}
    for name,(anchor,change,reason) in checks.items():
        if text.count(anchor)!=1: raise ValueError('missing independent fixture insertion')
        main.write_text(text.replace(anchor,change))
        try: rc,log=capture(flags,work,ok=False)
        finally: main.write_text(text)
        messages=re.findall(r'^error(?:\[([^\]]+)\])?: ([^\n]+)',log,re.M)
        present=[code if code else msg for code,msg in messages if not msg.startswith('could not compile')]
        if not rc or reason not in present or change not in log:
            raise ValueError('missing Rust rejection for '+name+'\n'+log)
        rejected[name]=reason
    return rejected


def negatives(work,scheduler,flags):
    src=scheduler.with_name('private_ports.rs')
    text=src.read_text()
    cases={
        'mint prior row instead of admitted row':('admit','let grant=Grant{slot,attempt,context,id};','let grant=Grant{slot:0,attempt,context,id};'),
        'submit through first registered port':('submit','hub.store.apply(self.grant.slot,SharedOp::Request(body))','hub.store.apply(0,SharedOp::Request(body))'),
        'deliver from first registered port':('deliver','hub.store.deliver(self.grant.slot)','hub.store.deliver(0)'),
        'service answers for first port':('serve','hub.store.apply(self.grant.slot,SharedOp::Serve(mode))','hub.store.apply(0,SharedOp::Serve(mode))'),
        'skip stored request ID check':('accepts','confined_boundary::policy::same_bytes(&p.id,&grant.id)','true'),
    }
    failures={}
    for name,(method,old,new) in cases.items():
        if text.count(old)!=1: raise ValueError('mutation anchor changed: '+name)
        src.write_text(text.replace(old,new))
        try: rc,log=capture([*flags,'--verify-only-module','private_ports','--verify-function','*'+method,scheduler],work,ok=False)
        finally: src.write_text(text)
        reasons=sorted(set(re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)\n'
                r'\s*--> [^\n]*private_ports\.rs:\d+:',log,re.M)))
        if (not rc or not reasons or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'timed? ?out|rlimit|resource limit|error\[E',log,re.I)):
            raise ValueError('missing semantic rejection for '+name+'\n'+log)
        failures[name]=reasons
    return failures


def flags(work,verus):
    return [verus,'--crate-type','lib','--crate-name','ports','--triggers-mode','silent','--num-threads','4','--out-dir',work,
            '--import',f'confined_boundary={work}/boundary.vir','--extern',f'confined_boundary={work}/libconfined_boundary.rlib']


def assemble(verus,b,s,boundary_count,joined,observation,rejected):
    inputs=[Path(__file__),MODULE,PRIOR,Path(shared.__file__),HERE/'private_ports_vectors.rs',HERE/'resident_admission_vectors.rs',
            HERE/'shared_conversations_vectors.rs',HERE/'snow_traffic.rs',ROOT/'tee/src/noise.rs',ROOT/'tee/src/memory.rs',
            ROOT/'tee/Cargo.lock',HERE/'check_executable_observer.py',HERE/'check_flight_history.py']
    return {'verified_production_boundary':boundary_count,'verified_scoped_scheduler':joined,'host_runtime':observation,
            'semantic_controls':rejected,
            'input_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in inputs},
            'production_sources':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'scheduler_sources':{p.name:sha(p) for p in sorted(s.parent.glob('*.rs'))},
            'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


def run(work,verus):
    b,s=stage(work)
    count=strict([verus,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating','--compile','--export',
                  work/'boundary.vir','--out-dir',work,'--triggers-mode','silent','--num-threads','4',b],work)
    base=flags(work,verus)
    joined=strict([*base,'--no-cheating',s],work)
    observation=runtime(work,verus,b,s)
    controls=negatives(work,s,base)
    return assemble(verus,b,s,count,joined,observation,controls)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory() as tmp:
        evidence=run(Path(tmp),args.verus.resolve())
    print(json.dumps(evidence,indent=2,sort_keys=True))
