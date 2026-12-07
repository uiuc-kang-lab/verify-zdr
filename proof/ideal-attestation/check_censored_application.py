#!/usr/bin/env python3
"""Replay the joined measured, closed-public and censored terminal application proofs."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_closed_public_application as previous

HERE,ROOT=previous.HERE,previous.ROOT
joint=previous.joint
sha=previous.overlap.sha
ARTICLE=HERE/'censored_application.rs'
FIXTURE=HERE/'censored_application_fixture.rs'
PARENT=HERE/'closed_public_application_evidence.json'
PIN='19334fac49a49e3479e944e17f22bf37c2baf78903fe9039712562829d69841e'

def parents(v):
    previous.parents(v);previous.overlap.checked(PARENT,PIN)
    parent=json.loads(PARENT.read_bytes())
    for path,digest in (parent['inputs_sha256']|parent['parents_sha256']).items():
        previous.overlap.checked(ROOT/path,digest)
    for name,digest in parent['tools_sha256'].items():
        previous.overlap.checked(v.parent/name,digest)
    return parent


def stage(work):
    entry=previous.stage(work)
    p=json.loads(PARENT.read_bytes())
    if joint.staged_sources(work)!=p['staged_experiment_sha256']:raise ValueError('different closed application stage')
    with entry.open('a') as out:
        for path in (ARTICLE,FIXTURE):
            shutil.copyfile(path,entry.with_name(path.name));out.write(f'\ninclude!("{path.name}");\n')
    return entry

CONTROLS=(
    ('lower','use_larger_claim','if a<b{a}else{b}','if a<b{b}else{a}'),
    ('classified_source','discard_common_total','weight(left)==w,weight(right)==w,keys(c).no_duplicates(),bounds(left,lr,c,true)',
     'weight(left)==w,keys(c).no_duplicates(),bounds(left,lr,c,true)'),
    ('classified_source','allow_overlapping_claims','weight(left)==w,weight(right)==w,keys(c).no_duplicates(),bounds(left,lr,c,true)',
     'weight(left)==w,weight(right)==w,bounds(left,lr,c,true)'),
    ('classified_source','drop_reference_lower_certification','bounds(left,lr,c,true),bounds(right,rr,c,false),',
     'bounds(left,lr,c,true),'),
    ('classified_source','discard_source_payoff','consistent(left,lr,lv,test),consistent(right,rr,rv,test),',
     'consistent(left,lr,lv,test),'),
    ('visible_ballot','treat_still_running_prefix_as_final','Evidence::OnlyPrefix(_)=>None,',
     'Evidence::OnlyPrefix(part)=>Some(seq![Cell::Stopped(part)]),'),
    ('visible_ballot','credit_open_as_closed','if !gate(t.0) && t.1.len()==0{Some(seq![Cell::Closed(t.0)])}',
     'if true{Some(seq![Cell::Closed(t.0)])}'),
    ('visible_ballot','erase_stopped_bytes','Cell::Stopped(p)=>halted(p)','Cell::Stopped(p)=>false'),
    ('valid_ballot','credit_every_interruption_as_closed','Outcome::Interrupted(_)=>None','Outcome::Interrupted(p)=>Some(p.completed_prefix)'),
    ('witness_populations','pretend_witness_is_entire_arm','weight(ls)+weight(lu)==w,weight(rs)+weight(ru)==w','weight(ls)==w,weight(rs)==w'),
    ('witness_populations','omit_right_witness_marginal','bounds(ls,lt,c,true),bounds(rs,rt,c,false),','bounds(ls,lt,c,true),'),
    ('uninterrupted','replace_complete_source_record','None=>Outcome::Complete(app::record(p,w,s,v,h,ticket))',
     'None=>Outcome::Complete((ticket.0.1,Seq::empty()))'),
)
def controls(w,v,entry):
    p=entry.with_name(ARTICLE.name);original=p.read_text();result={}
    for fn,name,old,new in CONTROLS:
        if original.count(old)!=1:raise ValueError('ambiguous control '+name)
        p.write_text(original.replace(old,new))
        try:
            rc,log=joint.private.cp.capture([*previous.flags(w,v),'--verify-only-module','censored_application','--verify-function','*'+fn,entry],w,ok=False)
        finally:p.write_text(original)
        fail=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not rc or not fail or ARTICLE.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('invalid semantic control '+name+'\n'+log)
        result[name]=fail[1]
    return result


def evidence(w,v,counts,n,neg,bundle):
    parent=parents(v)
    if counts!=parent['strict_addressed_prerequisites']:raise ValueError('different dependency counts')
    for p in (ARTICLE,FIXTURE):previous.overlap.checked(bundle/p.relative_to(ROOT),sha(p))
    files=(Path(__file__).resolve(),Path(previous.__file__),ARTICLE,FIXTURE)
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'tools_sha256':parent['tools_sha256'],'strict_addressed_prerequisites':counts,'strict_joined_article':n,
            'staged_experiment_sha256':joint.staged_sources(bundle),'semantic_controls':neg,
            'record_fixture':{'weight_per_arm':10,'left_accepted':7,'right_accepted':5,'closed_credit':2,
                'closed_and_stopped_credit':4,'left_interrupted':3,'right_interrupted':7,'left_witnessed':7,'right_witnessed':5,'conservative_gap_tickets':8,'with_stops_gap_tickets':6}}

def verify(w,v):
    parents(v);counts=joint.dependencies(w,v)
    bundle=w/'joined';entry=stage(bundle)
    n=joint.private.cp.strict([*previous.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,counts,n,controls(w,v,entry),bundle)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    opts=cli.parse_args()
    if not opts.verus:cli.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='censored-application-') as tmp:
        print(json.dumps(verify(Path(tmp),opts.verus.resolve()),sort_keys=True,indent=2))
