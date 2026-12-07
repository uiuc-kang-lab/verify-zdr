#!/usr/bin/env python3
"""Replay finite sequential query caps against the actual packet program and signed expression."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

import check_sequential_packet_application as seq

prior, HERE, ROOT = seq.prior, seq.HERE, seq.ROOT
sys.path.insert(0,str(ROOT/'proof/noise-packets'))
import packet_advantage_inputs as packet_inputs
import query_resources as resources

PARENT = HERE/'sequential_packet_application_evidence.json'
PIN = 'e0c077fd1c13be41c4a5e732c0ed03752c0f9fd5ddf6c955ca35b52ea83cfd04'
ARTICLE = HERE/'sequential_query_budget.rs'
APPLICATION = HERE/'sequential_query_budget_application.rs'
VECTORS = HERE/'sequential_query_budget_vectors.rs'
TYPED = HERE/'sequential_query_budget_typed.rs'

def parents(v):
    seq.parents(v)
    if prior.retained.sha(PARENT)!=PIN:
        raise ValueError('different sequential application')
    p=seq.read(PARENT)
    for name,h in (p['inputs_sha256'] | p['parents_sha256']).items():
        if prior.retained.sha(ROOT/name)!=h:
            raise ValueError('changed parent input '+name)
    for name,h in p['tools_sha256'].items():
        if prior.retained.sha(v.parent/name)!=h:
            raise ValueError('changed tool '+name)
    return p


def theorem():
    anchor='pub proof fn complete<'
    before=seq.APPLICATION.read_text().split(anchor)[1]
    after=APPLICATION.read_text().split(anchor)[1]
    for b in ('f','r'):
        old=f'envelope(lo.cfg,lo.h,{b})'
        new=f'envelope(lo.cfg,lo.h,D::limit() as nat,{b})'
        if after.count(new)!=1:
            raise ValueError('different finite envelope')
        after=after.replace(new,old)
    if before!=after:
        raise ValueError('transfer theorem changed beyond the resource envelope')
    return hashlib.sha256((anchor+before).encode()).hexdigest()


def stage(bundle):
    theorem()
    entry=seq.stage(bundle)
    if prior.joint.staged_sources(bundle/'measured')!=seq.read(PARENT)['staged_experiment_sha256']:
        raise ValueError('changed frozen sequential application')
    with entry.open('a') as out:
        for p in (ARTICLE,APPLICATION):
            shutil.copyfile(p,entry.with_name(p.name))
            out.write(f'\ninclude!("{p.name}");\n')
    return entry

CASES=(
    (ARTICLE,'sequential_budget','account','omit_the_first_setup_call',
     'Input::Start=>if k>0{1}else{0}', 'Input::Start=>0'),
    (ARTICLE,'sequential_budget','account','skip_last_possible_context',
     'Input::Context|Input::Prologue=>k','Input::Context|Input::Prologue=>if k>0{(k-1) as nat}else{0}'),
    (ARTICLE,'sequential_budget','account','ignore_the_suffix_rounds','else {rounds} }','else {0} }'),
    (ARTICLE,'sequential_budget','account','charge_only_suffix_commands','cmds.len()<=setup_commands(k)+suffix_limit(k,rounds)',
     'cmds.len()<=suffix_limit(k,rounds)'),
    (ARTICLE,'sequential_budget','account','charge_only_suffix_submissions','log.len()<=setup::reserve(k)+suffix_limit(k,h.rounds)',
     'log.len()<=suffix_limit(k,h.rounds)'),
    (ARTICLE,'sequential_budget','signed_caps','swap_first_public_resource','[initiator,initiator,responder,responder,initiator,responder,initiator,epochs,1,sessions]',
     '[responder,initiator,responder,responder,initiator,responder,initiator,epochs,1,sessions]'),
    (ARTICLE,'sequential_budget','signed_caps','give_zero_contexts_live_sessions','let clients=if e==0{0}else{c};','let clients=c;'),
    (ARTICLE,'sequential_budget','signed_caps','treat_zero_setup_as_open','let eligible=if k==0{0}else{rounds};','let eligible=rounds;'),
    (ARTICLE,'sequential_budget','execute','ignore_prefix_vote_orientation','(r,limit,rounds,width,raw,flip)','(r,limit,rounds,width,raw,!flip)'),
    (APPLICATION,'sequential_budget_application','complete','remove_reverse_signed_bound',
     '&& signed(no,yes,w,reported(r.counts,r.nums),r.den)','&& true'),
)

def controls(w,v,entry):
    results={}
    for file,module,fun,name,old,new in CASES:
        p=entry.with_name(file.name)
        saved=p.read_text()
        if saved.count(old)!=1:raise ValueError('ambiguous mutation '+name)
        p.write_text(saved.replace(old,new))
        try:
            rc,log=prior.joint.private.cp.capture([*prior.flags(w,v),'--verify-only-module',module,'--verify-function','*'+fun,entry],w,ok=False)
        finally:
            p.write_text(saved)
        fail=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not rc or not fail or file.name+':' not in log or not re.search(
                r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
                r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('invalid semantic control '+name+'\n'+log)
        results[name]=fail[1]
    return results


def replay(w,v):
    def compile_and_run(source,tmp):
        exe=tmp/(source.stem+'-run')
        prior.joint.private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols',
            '-L',f'dependency={w}','-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib',
            '--extern',f'query_driver={w}/libquery_driver.rlib','--extern',f'reached_packet_application={w}/libreached_packet_application.rlib',
            source,'-o',exe],w)
        return prior.joint.private.cp.capture([exe],w)[1].splitlines()
    with tempfile.TemporaryDirectory(prefix='finite-query-vectors-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        tmp=Path(tmp);fixed=seq.VECTORS.read_text()
        for old,new in (
            ('sequential_driver::{acquire,finish},','sequential_driver::acquire, sequential_budget::{finish,signed_caps},'),
            ('finish::<u16,u8,Agent,_>(reached,1','finish::<u16,u8,Agent,_,Authority>(reached,limit,1'),
            ('finish::<u16,u8,Agent,_>(r,1','finish::<u16,u8,Agent,_,Authority>(r,2,1'),
            ('fn main(){','fn previous_vectors(){')):
            if fixed.count(old)!=1:raise ValueError('different existing typed experiment')
            fixed=fixed.replace(old,new)
        fixture=tmp/'typed.rs';fixture.write_text(fixed+'\n'+TYPED.read_text())
        typed=compile_and_run(fixture,tmp)
        if len(typed)!=2 or not typed[-1].startswith('38 whole-program executions checked'):
            raise ValueError('different typed checks')
        result=[]
        for line in compile_and_run(VECTORS,tmp):
            e,c,k,r,tail=line.split(' ',4)
            e,c,k,r=map(int,(e,c,k,r))
            ordered=json.loads(tail)
            # --commands in the original calculator describes every public
            # command. Only its signed-field projection is compared at B.
            b=r if k else 0
            q=resources.specialize(e,c,b)
            want=[q['driver_query_caps'][i[1:]] if i.startswith('#') else q['replication'][i] for i in packet_inputs.COUNTS]
            if ordered!=want:raise ValueError('verified field differs from the signed calculator '+line)
            result.append(dict(epochs=e,attempts=c,setup_limit=k,suffix_rounds=r,counts=ordered))
        if len(result)!=8:raise ValueError('missing signed cap case')
        return typed[-1],result


def evidence(w,v,counts,driver,n,neg,typed,caps,bundle):
    parent=parents(v)
    if counts!=parent['strict_addressed_prerequisites'] or driver!=parent['strict_extended_query_driver']:
        raise ValueError('different strict prerequisites')
    if prior.retained.sha(w/'multi_query_driver.rs')!=parent['staged_query_driver_sha256']:
        raise ValueError('changed query driver')
    source=prior.joint.staged_sources(bundle/'measured')
    for p in (ARTICLE,APPLICATION):
        if prior.retained.sha(p)!=source[str(p.relative_to(ROOT))]:
            raise ValueError('article changed during replay')
    sources=(Path(__file__).resolve(),Path(seq.__file__),ARTICLE,APPLICATION,VECTORS,TYPED,seq.VECTORS,
        Path(resources.__file__),Path(packet_inputs.__file__))
    return dict(parents_sha256={str(PARENT.relative_to(ROOT)):PIN},
        inputs_sha256={str(p.relative_to(ROOT)):prior.retained.sha(p) for p in sources},
        tools_sha256=parent['tools_sha256'],selected_game_sha256=parent['selected_game_sha256'],
        strict_addressed_prerequisites=counts,strict_extended_query_driver=driver,strict_joined_article=n,
        staged_experiment_sha256=source,staged_query_driver_sha256=parent['staged_query_driver_sha256'],
        restored_sequential_theorem_sha256=theorem(),signed_field_order=list(packet_inputs.COUNTS),
        cap_vectors=caps,semantic_controls=neg,typed_experiments=typed)


def verify(w,v):
    parents(v);counts=prior.joint.dependencies(w,v);driver=seq.setup.driver(w,v)
    bundle=w/'budget';entry=stage(bundle)
    n=prior.joint.private.cp.strict([*prior.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    neutral=controls(w,v,entry);typed,caps=replay(w,v)
    return evidence(w,v,counts,driver,n,neutral,typed,caps,bundle)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    opts=cli.parse_args()
    if not opts.verus:cli.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='sequential-query-budget-') as tmp:
        print(json.dumps(verify(Path(tmp),opts.verus.resolve()),sort_keys=True,indent=2))
