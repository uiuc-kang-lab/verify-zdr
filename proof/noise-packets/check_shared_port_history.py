"""Verify all private owners against one global event ledger."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import check_ideal_port_events as lifecycle
from check_executable_observer import capture,sha,strict
HERE,ROOT=lifecycle.HERE,lifecycle.ROOT
PRIOR=HERE/'ideal_port_events_evidence.json'
ARTICLE=HERE/'shared_port_history.rs'
OPS=HERE/'shared_port_history_ops.rs'


def extend(s):
    m=s.parent/'private_ports/ideal_port_events.rs'
    code=m.read_text()
    code=lifecycle.once(code,'ensures v.0.valid(),v.0.log().len()==0,v.0.base().view().machine()==s,', 'ensures v.0.valid(),v.0.base().view().entries().len()==0,v.0.log().len()==0,v.0.base().view().machine()==s,')
    anchor='&&& v.client.limit()==mr && p.request_limit()==mr'
    code=lifecycle.once(code,anchor,anchor+'''
                &&& v.wire==old(self).base().view().entries().len()
                &&& final(self).base().view().entries().len()==old(self).base().view().entries().len()+1''')
    index=code.index('ensures final(ledger).valid()',code.index('pub fn submit<'))
    code=code[:index]+code[index:].replace('ensures final(ledger).valid()',
        'ensures final(ledger).base().view().entries().len()==old(ledger).base().view().entries().len(), final(ledger).valid()',1)
    m.write_text(code+'\npub mod shared_port_history;\n')
    folder=m.with_suffix('');folder.mkdir()
    (folder/'shared_port_history.rs').write_text(ARTICLE.read_text()+OPS.read_text())


def stage(work):
    ev=json.loads(PRIOR.read_bytes())
    if sha(PRIOR)!='583bd87690c63347f0b735146a5da324b87bcaea6d1a109c11ed01458d289250':raise ValueError('different ideal ledger')
    for path,h in ev['inputs_sha256'].items():
        if sha(ROOT/path)!=h:raise ValueError('changed predecessor '+path)
    b,s=lifecycle.stage(work)
    if {str(p.relative_to(s.parent)):sha(p) for p in s.parent.rglob('*.rs')}!=ev['staged_scheduler']:raise ValueError('changed ledger stage')
    if {str(p.relative_to(b.parent)):sha(p) for p in b.parent.rglob('*.rs')}!=ev['staged_boundary']:raise ValueError('changed production stage')
    extend(s)
    return b,s


def erased(work,v,b,s):
    from check_flight_history import dependencies
    f=work/'erased';f.mkdir()
    search=['-L',f'dependency={v.parent}','-L',f'dependency={f}']
    def lib(name,source,*extra):
        capture(['rustc','--edition=2021','--crate-name',name,'--crate-type','rlib','--out-dir',f,*search,
            '--extern',f'vstd={v.parent}/libvstd.rlib',*extra,source],f)
        return ['--extern',f'{name}={f}/lib{name}.rlib']
    boundary=lib('confined_boundary',b);dummy=lib('length_dummy',HERE/'length_dummy.rs',*boundary)
    network=lib('application_scheduler',s,*boundary)
    for name in ('memory','noise'):shutil.copyfile(ROOT/f'tee/src/{name}.rs',f/f'{name}.rs')
    harness=(HERE/'snow_traffic.rs').read_text().replace('fn seed(role:','pub(crate) fn seed(role:')
    old='let prologue = u64::try_from(call.context).unwrap().to_be_bytes();'
    if harness.count(old)!=2:raise ValueError('changed fixture binding')
    (f/'snow_traffic.rs').write_text(harness.replace(old,'let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());'))
    previous=(HERE/'shared_conversations_vectors.rs').read_text()
    handler=previous[previous.index('struct Personal'):previous.index('type Shared=')]
    helpers=previous[previous.index('fn send_piece('):previous.index('fn run(fail_one:')].replace('&mut Shared',"&mut PortHub<'_>")
    source=(HERE/'resident_admission_vectors.rs').read_text().split('fn transfer(',1)[0]+handler+(HERE/'shared_port_history_vectors.rs').read_text().replace('// PUBLIC_HELPERS',helpers)
    (f/'main.rs').write_text(source)
    lock=ROOT/'tee/Cargo.lock';shutil.copyfile(lock,f/'Cargo.lock')
    (f/'Cargo.toml').write_text(f"""
[package]
name="shared-port-history"
version="0.1.0"
edition="2021"
[[bin]]
name="shared-port-history"
path="main.rs"
[dependencies]
curve25519-dalek={{version="=4.1.3",default-features=false}}
sha2="=0.10.9"
zeroize="=1.8.2"
snow={{path={json.dumps(str(ROOT/"tee/vendor/snow"))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}}
""")
    capture(['cargo','metadata','--offline','--format-version=1'],f)
    packages=dependencies(f/'Cargo.lock')
    if not packages or not packages<=dependencies(lock):raise ValueError('changed registry packages')
    args=['cargo','rustc','--quiet','--release','--locked','--offline','--bin','shared-port-history','--',*search,*boundary,*dummy,*network]
    capture(args,f)
    result=capture([f/'target/release/shared-port-history'],f)[1].strip()
    expected='four same-ID two-owner schedules; distinct requests and outputs, pending retirement, Rust drop, unmatched delivery and completed retirement'
    if result!=expected:raise ValueError('missing shared registry schedule')
    failures={}
    main=f/'main.rs'
    anchor='let mut ac=Some(a.client);'
    for label,code,reason in [
        ('public wire cannot recover the registry','let _=r.public(0).r;','E0616'),
        ('private handle cannot be recreated from a wire address','let _=ac.as_ref().unwrap().grant;','E0616'),
        ('retired handle cannot be reused','let h=ac.take().unwrap();let _=h.retire(&mut r);let _=h.submit(&mut r,&[29]);','E0382'),
    ]:
        main.write_text(lifecycle.once(source,anchor,anchor+'\n        '+code))
        try:rc,log=capture(args,f,ok=False)
        finally:main.write_text(source)
        if not rc or reason not in re.findall(r'^error\[(E\d+)\]',log,re.M) or code not in log:
            raise ValueError('missing erased privacy boundary '+label+'\n'+log)
        failures[label]=reason
    return {'coverage':result,'erased_privacy':failures,'registry_packages':len(packages)}


def flags(work,v):
    return [v,'--crate-type','lib','--crate-name','accounted','--num-threads','4','--triggers-mode','silent','--out-dir',work,
            '--import',f'confined_boundary={work}/boundary.vir','--extern',f'confined_boundary={work}/libconfined_boundary.rlib']


def negative(work,s,base):
    path=s.parent/'private_ports/ideal_port_events/shared_port_history.rs';text=path.read_text()
    cases={
        'project on request ID alone':('appended','log.filter(|e:PrivateEvent<A>| e.grant()==g)','log.filter(|e:PrivateEvent<A>| e.grant().request_id()==g.request_id())'),
        'store different submitted bytes':('submit','row.body=Ghost(Some(body@));','row.body=Ghost(Some(Seq::empty()));'),
        'store different completed record':('deliver','row.record=Ghost(Some(p.record@));','row.record=Ghost(Some(Seq::empty()));'),
        'erase history on retirement':('retire','row.account=None;\n        proof{maintain','row.account=None;row.body=Ghost(None);\n        proof{maintain'),
        'leave retired account available':('retire','row.account=None;\n        proof{maintain','let _=row.account.is_some();\n        proof{maintain'),
    }
    rejected={}
    for label,(method,old,new) in cases.items():
        path.write_text(lifecycle.once(text,old,new))
        try:rc,log=capture([*base,'--verify-only-module','private_ports::ideal_port_events::shared_port_history','--verify-function','*'+method,s],work,ok=False)
        finally:path.write_text(text)
        reasons=sorted(set(re.findall(r'^error: (?:precondition not satisfied|postcondition not satisfied|assertion failed)(?=\n\s*--> [^\n]*shared_port_history\.rs:\d+:)',log,re.M)))
        if not rc or not reasons or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'error\[E|rlimit|timed? ?out|resource limit',log,re.I):
            raise ValueError('missing semantic rejection '+label+'\n'+log)
        rejected[label]=[d.removeprefix('error: ') for d in reasons]
    return rejected


def report(v,b,s,bc,sc,runtime,neg):
    inputs=[Path(__file__),Path(lifecycle.__file__),ARTICLE,OPS,PRIOR,HERE/'shared_port_history_vectors.rs',HERE/'shared_conversations_vectors.rs',
            HERE/'resident_admission_vectors.rs',HERE/'snow_traffic.rs',HERE/'check_flight_history.py',HERE/'check_executable_observer.py',
            ROOT/'tee/src/noise.rs',ROOT/'tee/src/memory.rs',ROOT/'tee/Cargo.lock']
    return {'verified_boundary':bc,'verified_registry_scheduler':sc,'erased':runtime,'semantic_controls':neg,
            'inputs_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in inputs},
            'staged_boundary':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'staged_scheduler':{str(p.relative_to(s.parent)):sha(p) for p in sorted(s.parent.rglob('*.rs'))},
            'tools_sha256':{n:sha(v.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


def run(work,v):
    b,s=stage(work)
    bc=strict([v,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating','--compile','--export',work/'boundary.vir',
               '--num-threads','4','--triggers-mode','silent','--out-dir',work,b],work)
    base=flags(work,v);sc=strict([*base,'--no-cheating',s],work)
    return report(v,b,s,bc,sc,erased(work,v,b,s),negative(work,s,base))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory() as tmp:r=run(Path(tmp),a.verus.resolve())
    print(json.dumps(r,indent=2,sort_keys=True))
