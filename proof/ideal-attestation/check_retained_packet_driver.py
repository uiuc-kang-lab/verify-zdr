#!/usr/bin/env python3
"""Replay the original packet driver across a live prefix-to-suffix handoff."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_unconditioned_packet_application as prior

joint = prior.measured.joint
HERE,ROOT = prior.HERE,prior.ROOT
ARTICLE = HERE/'retained_packet_driver.rs'
SLOTS = HERE/'retained_packet_driver_slots.rs'
FIXTURE = HERE/'retained_packet_driver_fixture.rs'
REPLAY = HERE/'retained_packet_driver_replay.rs'
PARENT = HERE/'unconditioned_packet_application_evidence.json'
PIN = '80f8cd75dda342881ea7d39f6de0ac6253a0cd6d8b3831b3f325f8326e2a4767'
sha = prior.sha
POST = '''
        &&& ({
            let t=crate::retained_packet_driver::trace(R::plan(),R::publish(),P::game(),obs,m,s,g,h,tape(coins@));
            &&& final(d).snapshot()==t.snapshot && final(port).state()==t.secret && final(r).local()==t.local
            &&& final(port).invocations()==old(port).invocations()+crate::retained_packet_driver::wires(replies)
        })'''
STEP = '''
                let t=crate::retained_packet_driver::trace(R::plan(),R::publish(),P::game(),obs,m,so,seed,h,tape(coins@));
                assert(tape(coins@).len()==coins.len());
                let after=crate::retained_packet_driver::trace(R::plan(),R::publish(),P::game(),obs,next_m,next_s,next,next_h,tape(tail@));
                assert(t.snapshot==after.snapshot && t.secret==after.secret && t.local==after.local);
                let full_wires=crate::retained_packet_driver::wires(all);
                let remaining=crate::retained_packet_driver::wires(rest);
                if let Some(w)=packet{assert(full_wires==seq![w]+remaining);assert(old_wires+full_wires =~= new_wires+remaining);}
                else{assert(full_wires==remaining);}
'''
INSERTIONS = (
    ('&&& log.len()<=coins.len() && final(d).valid()', POST),
    ('let ghost oldq=q.calls@;let ghost n=port.invocations().len();', '\n    let ghost old_wires=port.invocations();'),
    ('let ghost next=port.state();let ghost newq=q.calls@;let ghost after_n=port.invocations().len();',
     '\n            let ghost next_m=r.local();let ghost next_s=d.snapshot();let ghost next_h=r.past();let ghost new_wires=port.invocations();'),
    ('assert(next.words.take(cut) =~= seed.words.take(cut));',STEP),
    ('assert(seed.words.take(seed.words.len() as int) =~= seed.words);',
     '\n    proof{let empty=Seq::<pe::Wire>::empty();assert(old_wires+empty =~= old_wires);assert(tape(coins@).len()==coins.len());}'),
)


def strengthened(source):
    result=source
    for anchor,new in INSERTIONS:
        if result.count(anchor)!=1 or new in result:
            raise ValueError('changed original drive body')
        result=result.replace(anchor,anchor+new)
    if source!=strip_additions(result):
        raise ValueError('unexpected executable modification')
    return result


def strip_additions(result):
    for anchor,new in reversed(INSERTIONS):
        result=result.replace(anchor+new,anchor)
    return result


def parents(v):
    prior.parents(v)
    saved=json.loads(PARENT.read_bytes())
    if sha(PARENT)!=PIN:
        raise ValueError('different unconditioned application')
    for group in ('parents_sha256','inputs_sha256'):
        for path,digest in saved[group].items():
            if sha(ROOT/path)!=digest:
                raise ValueError('changed parent input '+path)
    for name,digest in saved['tools_sha256'].items():
        if sha(v.parent/name)!=digest:
            raise ValueError('changed tool '+name)
    return saved


def stage(work):
    entry=prior.stage(work)
    saved=json.loads(PARENT.read_bytes())
    if joint.staged_sources(work/'measured')!=saved['staged_experiment_sha256']:
        raise ValueError('different application experiment')
    path=entry.with_name('middle_packet_reduction.rs')
    path.write_text(strengthened(path.read_text()))
    with entry.open('a') as output:
        for f in (ARTICLE,FIXTURE):
            shutil.copyfile(f,entry.with_name(f.name))
            output.write('\ninclude!("'+f.name+'");\n')
    return entry


def driver(w,v):
    p=w/'retained_query_driver.rs';prior.packet.packet.stage_driver(p)
    receipt=json.loads((HERE/'packet_environment_evidence.json').read_text())
    prior.packet.packet.checked(p,receipt['staged_driver_sha256'])
    # Larger module changes solver term order. The original obligation is
    # replayed unchanged with a larger solver budget for Snapshot::next.
    old='#[verifier::rlimit(20)]\n    pub proof fn next('
    source=p.read_text()
    if source.count(old)!=1:
        raise ValueError('changed scheduler proof-budget anchor')
    p.write_text(source.replace(old,old.replace('(20)','(80)'))+'\n'+SLOTS.read_text())
    return joint.private.cp.strict([v,'--crate-type','lib','--crate-name','query_driver','--num-threads','1','--triggers-mode','silent',
        '--no-cheating','--compile','--export',w/'query_driver.vir','--out-dir',w,p],w)


def flags(w,v):
    args=prior.flags(w,v)
    args[args.index('--crate-name')+1]='retained_packet_driver'
    return args


def live(w,v):
    with tempfile.TemporaryDirectory(prefix='retained-vector-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe=Path(tmp)/'vectors'
        joint.private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols',
            '-L',f'dependency={w}','-L',f'dependency={v.parent}',
            '--extern',f'retained_packet_driver={w}/libretained_packet_driver.rlib',
            '--extern',f'query_driver={w}/libquery_driver.rlib',REPLAY,'-o',exe],w)
        _,out=joint.private.cp.capture([exe],w)
    fields=dict((k,int(v)) for k,v in (field.split('=') for field in out.strip().split()))
    expected={'executions':15344,'accepts':7672,'silent_receives':3808,'protected_sends':3712,'initiator_flights':768,'closed_bootstraps':7672}
    if fields!=expected:
        raise ValueError('unexpected finite continuation '+out)
    return fields


def evidence(w,v,counts,n_driver,whole,fixture,root):
    parent=parents(v)
    if counts!=parent['strict_addressed_prerequisites']:
        raise ValueError('different addressed source verification')
    formal=(Path(__file__).resolve(),ARTICLE,SLOTS,FIXTURE,REPLAY,Path(prior.__file__),
            HERE/'middle_packet_reduction.rs',HERE/'packet_environment_schedule.rs',HERE/'packet_environment.rs')
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},'tools_sha256':parent['tools_sha256'],
            'inputs_sha256':{str(f.relative_to(ROOT)):sha(f) for f in formal},
            'staged_experiment_sha256':joint.staged_sources(root/'measured'),
            'staged_query_driver_sha256':sha(w/'retained_query_driver.rs'),
            'strict_addressed_prerequisites':counts,'strict_extended_query_driver':n_driver,'strict_joined_article':whole,
            'restored_original_driver_source_sha256':sha(HERE/'middle_packet_reduction.rs'),'finite_experiments':fixture}


def finish(w,v,counts):
    root=w/'retained'
    entry=stage(root)
    n_driver=driver(w,v)
    whole=joint.private.cp.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,counts,n_driver,whole,live(w,v),root)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:
        parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='retained-packet-driver-') as tmp:
        w=Path(tmp);v=args.verus.resolve();parents(v)
        result=finish(w,v,joint.dependencies(w,v))
    print(json.dumps(result,sort_keys=True,indent=2))
