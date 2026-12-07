#!/usr/bin/env python3
"""Replay the original workload, reached-endpoint and stopped-source proofs in one crate."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
import scenarios
from stage import BASE,HERE,PINS,EXEC,RISK,LAW,load,receipts,sha,stage

MUTATIONS={
    'omit_the_remaining_unknown_execution':('compose','else if x_diff{Some(Bill::Residual)}','else if x_diff{None}'),
    'ignore_matched_prior_model_cost':('compose','if model!=0{Some(Bill::Model)}','if model!=0{None}'),
    'accept_partial_refused_handoff':('compose','!b::active(c,pack) ==> issued(ys[k.0].0,f)==s::observation(left[k.1].0)','!b::active(c,pack) ==> true'),
    'overcharge_every_raw_entropy_bucket':('compose','else if h.is_some(){Some(Bill::Entropy(h.unwrap()))}','else if h.is_some(){Some(Bill::Entropy(g::Cause::RepeatedKey))}'),
    'independent_hidden_simulator_reply':('compose','&&& y.returns==s::simulate(plan,y.hist)','&&& true'),
    'current_signal_used_as_prior_return':('schedule','h[slot.at as int-1].0','h[slot.at as int].0'),
    'charge_generation_after_first_divergence':('schedule','if meet(l,r,s.at){prior.push','if true{prior.push'),
    'claim_pending_collector_returned':('schedule','risk::seed(a,returned)==risk::seed(b,returned)','risk::seed(a,true)==risk::seed(b,returned)'),
}


FOCUS=('allocation','allocation','preserved_cut','allocation','same_program','causal','co_registered','lengths')

def verify(root,verus,scratch,certs):
    ev=receipts(root)
    owner=load('original_model_parent',root/'proof/interleaved-issued-application/check.py')
    initial=owner.verify_inputs(root,verus)
    deps=owner.imports(root,verus,scratch/'deps',certs,initial[owner.MODEL])
    p,entry=stage(root,scratch)
    cmd=p.command(verus,deps,entry.parent)
    pos=p.run([*cmd,'--no-cheating',entry],entry.parent);count=p.COUNT.search(pos.stdout)
    if pos.returncode or not count or 'partial verification' in pos.stdout:raise ValueError(pos.stdout[-4500:])
    print('complete strict obligations',count[1],file=sys.stderr,flush=True)
    rejected={}
    for (label,(module,old,new)),focus in zip(MUTATIONS.items(),FOCUS,strict=True):
        path=entry.with_name(module+'.rs');base=path.read_text()
        try:
            path.write_text(p.replace(base,old,new));failure=p.run([*cmd,'--verify-only-module',module,'--verify-function','*'+focus,entry],entry.parent)
        finally:path.write_text(base)
        msg=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',failure.stdout,re.M)
        if not failure.returncode or not msg or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',failure.stdout) or re.search(r'error\[E|timed? ?out|resource limit|internal error',failure.stdout,re.I):
            raise ValueError('mutation did not fail semantically: '+label+'\n'+failure.stdout[-2500:])
        rejected[label]=msg[1]
        print('rejected',label,file=sys.stderr,flush=True)
    rows,invalid=scenarios.exercise(root)
    return {'schema':'stopped-entropy-application/v1','source_revision':BASE,'parents_sha256':PINS,
            'tools_sha256':ev[EXEC]['tools_sha256'],'rustc_sha256':ev[EXEC]['rustc_sha256'],
            'images':ev[RISK]['images'],'strict_no_cheating':int(count[1]),'proof_controls':rejected,'input_controls':invalid,
            'staged_sha256':{p.name:sha(p) for p in entry.parent.glob('*.rs')},
            'inputs_sha256':{**{'proof/stopped-entropy-application/'+p.name:sha(p) for p in HERE.iterdir()
                               if p.is_file() and p.name!='evidence.json'},
                              **{k:sha(root/k) for k in ['proof/entropy-key-hazards/price.py','proof/issued-execution-history/stage.py',
                                'proof/joint-workload-refinement/refine.py','proof/joint-workload-refinement/cases.py','proof/joint-workload-refinement/captures.json']}},
            'profiles':rows,'scope':{'edge':'ordinary device to reached entropy-substituted terminal population',
                'program':'one fixed ordinal/previous public signal program on every reached final endpoint',
                'unknown_vote_interval':[0,1],'joint_source_and_endpoint_correspondence':'required',
                'unrelated_observation_changes':'charged','original_refusals_and_unmatched':'exact full known copies',
                'deployment_weights':None,'production_epsilon':None}}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--verus',type=Path,required=True)
    p.add_argument('--sources',type=Path,default=HERE.parents[1]);p.add_argument('--verified-imports',type=Path);p.add_argument('--output',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='stopped-entropy-') as d:
        r=verify(a.sources.resolve(),a.verus.resolve(),Path(d),a.verified_imports.resolve() if a.verified_imports else None)
    s=json.dumps(r,sort_keys=True,indent=2)+'\n'
    if a.output:a.output.write_text(s)
    else:print(s,end='')
if __name__=='__main__':main()
