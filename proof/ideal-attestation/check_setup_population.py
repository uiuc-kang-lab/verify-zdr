#!/usr/bin/env python3
"""Verify finite conditional transport of the actual sequential setup and full application."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_sequential_query_budget as budget
import setup_population_vectors as finite

seq, prior = budget.seq, budget.prior
HERE, ROOT = budget.HERE, budget.ROOT
PARENT = HERE/'sequential_query_budget_evidence.json'
PIN = '9c61cf6a3cec83428185f34af4c14a9c78725fc81afd6e6fa8824a76c0c38438'
CORE, ARM, WHOLE, NATIVE = (HERE/name for name in (
    'setup_population_coupling.rs', 'setup_population_application.rs', 'setup_population_complete.rs',
    'setup_population_vectors.rs'))
CASES = (
    (CORE,'setup_population','next_column','allow_future_dependent_hidden_split',
     'a(i)*d==xs[i].1*m && (a(i)>0 ==> xs[i].1>0)', '(a(i)>0 ==> xs[i].1>0)'),
    (CORE,'setup_population','transport','discard_public_first_discrepancy',
     'if a!=b {if public_loss{mass(left)}else{0nat}}','if a!=b {0nat}'),
    (CORE,'setup_population','terminal','discard_handoff_residual_discrepancy',
     'if (self.equal)(x[i].0,y[j].0){0nat}else{(self.terminal)(h,i,j)}',
     'if (self.equal)(x[i].0,y[j].0){0nat}else{0nat}'),
    (CORE,'setup_population','accounted','double_count_terminal_disagreement',
     'if (self.equal)(x[i].0,y[j].0){0nat}else{(self.terminal)(h,i,j)}',
     'if (self.equal)(x[i].0,y[j].0){0nat}else{2*(self.terminal)(h,i,j)}'),
    (CORE,'setup_population','terminal','omit_terminal_right_population',
     '&&& forall|j:int|0<=j<y.len() ==> sum(x.len(),|i:int|mat(i,j))==(#[trigger]y[j]).1',
     '&&& true'),
    (ARM,'setup_population_application','votes','ignore_a_live_challenger_residual',
     'a.0==b.0 && (strict || gate(a.0) ==> a==b)', 'a.0==b.0 && (strict ==> a==b)'),
    (ARM,'setup_population_application','equal_law','only_match_public_endpoints_in_strict_law',
     'a.0==b.0 && (strict || gate(a.0) ==> a==b)', 'a.0==b.0 && (gate(a.0) ==> a==b)'),
    (WHOLE,'setup_population_complete','complete','erase_left_setup_allowance',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc+rc}',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+rc}'),
    (WHOLE,'setup_population_complete','complete','erase_right_setup_allowance',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc+rc}',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc}'),
    (WHOLE,'setup_population_complete','complete','omit_reverse_signed_packet_constraint',
     '&& signed(no,yes,w,reported(r.counts,r.nums),r.den)', '&& true'),
)

def parents(v):
    budget.parents(v)
    if prior.retained.sha(PARENT)!=PIN:
        raise ValueError('different finite query budget receipt')
    p=seq.read(PARENT)
    for name,digest in (p['parents_sha256'] | p['inputs_sha256']).items():
        if prior.retained.sha(ROOT/name)!=digest:
            raise ValueError('different parent input '+name)
    for name,digest in p['tools_sha256'].items():
        if prior.retained.sha(v.parent/name)!=digest:
            raise ValueError('different verifier tool '+name)
    return p

def stage(bundle):
    e=budget.stage(bundle)
    if prior.joint.staged_sources(bundle/'measured')!=seq.read(PARENT)['staged_experiment_sha256']:
        raise ValueError('different finite query application stage')
    with e.open('a') as out:
        for path in (CORE,ARM,WHOLE):
            shutil.copyfile(path,e.with_name(path.name))
            out.write(f'\ninclude!("{path.name}");\n')
    return e

def controls(w,v,e):
    results={}
    for src,module,function,name,old,new in CASES:
        path=e.with_name(src.name)
        original=path.read_text()
        if original.count(old)!=1:
            raise ValueError('ambiguous control '+name)
        path.write_text(original.replace(old,new))
        try:
            code,log=prior.joint.private.cp.capture([*prior.flags(w,v),'--verify-only-module',module,
                '--verify-function','*'+function,e],w,ok=False)
        finally:
            path.write_text(original)
        fail=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not code or not fail or src.name+':' not in log or not re.search(
                r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
                r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('invalid semantic control '+name+'\n'+log)
        results[name]=fail[1]
    return results

def native(w,v):
    with tempfile.TemporaryDirectory(prefix='population-draw-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe=Path(tmp)/'vector'
        args=['rustc','--edition=2021','-A','dead_code','-C','opt-level=s','-C','strip=symbols',
              '-L',f'dependency={w}','-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib',
              '--extern',f'query_driver={w}/libquery_driver.rlib','--extern',f'reached_packet_application={w}/libreached_packet_application.rlib',
              NATIVE,'-o',exe]
        prior.joint.private.cp.capture(args,w)
        _,log=prior.joint.private.cp.capture([exe],w)
        if log.strip()!='8 reached suffix votes on 4 recorded sequential setup tickets; empty collection checked':
            raise ValueError('unexpected typed experiment '+log)
        return log.strip()

def finish(w,v,counts,driver,n,neg,typed,bundle):
    parent=parents(v)
    if counts!=parent['strict_addressed_prerequisites'] or driver!=parent['strict_extended_query_driver']:
        raise ValueError('different strict dependencies')
    if prior.retained.sha(w/'multi_query_driver.rs')!=parent['staged_query_driver_sha256']:
        raise ValueError('different query driver')
    source=prior.joint.staged_sources(bundle/'measured')
    files=(Path(__file__).resolve(),Path(budget.__file__),CORE,ARM,WHOLE,NATIVE,seq.VECTORS,Path(finite.__file__))
    inputs={str(p.relative_to(ROOT)):prior.retained.sha(p) for p in files}
    for p in (CORE,ARM,WHOLE):
        key=str(p.relative_to(ROOT))
        if source[key]!=inputs[key]:
            raise ValueError('different checked article '+key)
    return dict(parents_sha256={str(PARENT.relative_to(ROOT)):PIN},inputs_sha256=inputs,tools_sha256=parent['tools_sha256'],
        selected_game_sha256=parent['selected_game_sha256'],strict_addressed_prerequisites=counts,
        strict_extended_query_driver=driver,strict_joined_article=n,staged_experiment_sha256=source,
        staged_query_driver_sha256=parent['staged_query_driver_sha256'],signed_field_order=parent['signed_field_order'],
        semantic_controls=neg,typed_experiments=typed,finite_transport=finite.verify())

def verify(w,v):
    parents(v)
    counts=prior.joint.dependencies(w,v);driver=seq.setup.driver(w,v)
    bundle=w/'population';entry=stage(bundle)
    n=prior.joint.private.cp.strict([*prior.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return finish(w,v,counts,driver,n,controls(w,v,entry),native(w,v),bundle)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=ap.parse_args()
    if not args.verus:
        ap.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='setup-population-') as d:
        print(json.dumps(verify(Path(d),args.verus.resolve()),indent=2,sort_keys=True))
