#!/usr/bin/env python3
"""Check open and closed overlap of both measured complete public-history laws."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_measured_application as measured

HERE,ROOT=measured.HERE,measured.ROOT
ARTICLE=HERE/'measured_history_overlap.rs'
PARENT=HERE/'measured_application_evidence.json'
PIN='54cca1ff1cc4e1bf0df492a2b73a3396bda79c7e89c8c34373074109885f7f6e'
COUNTER=ROOT/'tee/boundary/src/finite_oracle.rs'
COPIES=HERE/'causal_trial_sampling.rs'
sha=measured.sha

def checked(p,pin):
    if sha(p)!=pin:
        raise ValueError('changed measured proof input '+str(p))

def stage(w):
    checked(PARENT,PIN)
    parent=json.loads(PARENT.read_bytes())
    for rel,pin in parent['inputs_sha256'].items():
        checked(ROOT/rel,pin)
    measured_root=w/'full-measured-stage'
    entry=measured.stage(measured_root)
    actual=measured.joint.staged_sources(measured_root)
    if actual!=parent['staged_experiment_sha256']:
        raise ValueError('different staged measured application')
    # Recheck both complete measured-prefix modules and the exact finite-law module.
    # The single required external helper is copied unchanged from the pinned source.
    for f in ('device_prefix.rs','measured_application_endpoints.rs'):
        shutil.copyfile(entry.with_name(f),w/f)
    shutil.copyfile(COUNTER,w/'finite_oracle.rs')
    src=(measured_root/COPIES.relative_to(ROOT)).read_text()
    first=src.index('pub open spec fn copies<');last=src.index('pub open spec fn tickets<',first)
    copies=src[first:last]
    if copies.count('pub open spec fn ')!=1:
        raise ValueError('ambiguous law reweighting operation')
    main=w/'lib.rs'
    main.write_text('pub mod finite_oracle;pub mod device_prefix;\n'
                    'pub mod trial_sampling {use vstd::prelude::*;use crate::finite_oracle::Law;verus! {\n'
                    +copies+'}}\ninclude!("measured_history_overlap.rs");\n')
    shutil.copyfile(ARTICLE,w/ARTICLE.name)
    return main,parent

CONTROLS=(
    ('group','compare_only_history_length','if e.1==history{1nat}else{0nat}','if e.1.len()==history.len(){1nat}else{0nat}'),
    ('supported','insert_repeated_history','if ks.contains(k){ks}else{ks.push(k)}','if ks.contains(k){ks.push(k)}else{ks.push(k)}'),
    ('sum_bound','take_larger_cell_mass','if pass(k){if l<=r{l}else{r}}else{0nat}','if pass(k){if l<=r{r}else{l}}else{0nat}'),
    ('listed','drop_reference_projection','projects(p.kernel,dev,true),projects(p.kernel,reference,false),\n        ks.no_duplicates(),covers','projects(p.kernel,dev,true),\n        ks.no_duplicates(),covers'),
    ('listed','charge_open_against_closed','weight(p.setup())<=a && p.stopped()<=b\n        &&& a+b','weight(p.setup())<=b && p.stopped()<=b\n        &&& a+b'),
    ('covered_table','allow_missing_positive_rows','requires represents(rows,t),contains_positive(ks,t),','requires represents(rows,t),'),
    ('project_cell','discard_exported_ticket_weight','|(row.0.1,row.1))','|(row.0.1,1nat))'),
    ('same_sum','use_device_table_twice','let a=amount(l,k);let b=amount(r,k);','let a=amount(l,k);let b=amount(l,k);'),
    ('tables','waive_first_difference_loss','p.total()<=p.bad()+yes+no','p.total()<=yes+no'),
)

def run(v,w,entry,control=None):
    args=[v,'--crate-type','lib','--crate-name','measured_history_overlap','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    if control:
        args+=['--verify-only-module','measured_history_overlap','--verify-function','*'+control]
    else:
        args+=['--no-cheating']
    p=subprocess.run([*args,entry],cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout

def controls(v,w,e):
    path=w/ARTICLE.name
    src=path.read_text();out={}
    for fn,label,old,new in CONTROLS:
        if src.count(old)!=1:
            raise ValueError('changed control '+label)
        path.write_text(src.replace(old,new))
        try:
            rc,log=run(v,w,e,fn)
        finally:
            path.write_text(src)
        error=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)$',log,re.M)
        if (not rc or not error or ARTICLE.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timed out|timeout|internal error',log,re.I)):
            raise ValueError('expected semantic rejection '+label+'\n'+log)
        out[label]=error[1]
    return out

def examples():
    # After the joint first step both own arms emit a common final event.
    # Unequal retained states also end the matched prefix, even at equal public events.
    opts=[((0,4),(0,4),2),((0,4),(1,9),2),((2,1),(2,8),1),
          ((3,6),(3,6),1),((3,6),(4,7),1),((4,7),(4,7),1)]
    left,right=Counter(),Counter();matched_open=matched_closed=bad=0
    for a,b,n in opts:
        left[a[0],5]+=n;right[b[0],5]+=n
        if a!=b:bad+=n
        elif a[0]<=2:matched_open+=n
        else:matched_closed+=n
    sums={True:0,False:0}
    for h in left.keys()|right.keys():
        sums[h[0]<=2]+=min(left[h],right[h])
    total=sum(left.values())
    assert (total,sum(right.values()),matched_open,matched_closed,bad,sums[True],sums[False])==(8,8,2,2,4,3,2)
    assert total-sum(sums.values())==3<bad
    # An eight-ticket deterministic second transition appends event 5 to every first-step row.
    # Repeating the per-ticket traversal keeps the constant width of the measured kernel at both steps.
    l2,r2=Counter(),Counter();good2=Counter();lost2=0
    for a,b,weight in opts:
        for _ in range(weight):
            for _ in range(8):
                l2[a[0],5]+=1
                r2[b[0],5]+=1
                if a==b:good2[a[0]<=2]+=1
                else:lost2+=1
    hi2=Counter()
    for h in l2.keys()|r2.keys():hi2[h[0]<=2]+=min(l2[h],r2[h])
    assert (sum(l2.values()),sum(r2.values()),good2[True],good2[False],lost2,hi2[True],hi2[False])==(64,64,16,16,32,24,16)
    return {'arm_total':total,'open_overlap':sums[True],'closed_overlap':sums[False],
            'matched_open':matched_open,'matched_closed':matched_closed,'actual_first_difference':bad,
            'first_difference_lower':total-sum(sums.values()),
            'two_step_width_eight':{'total':sum(l2.values()),'matched_open':good2[True],'matched_closed':good2[False],
                'actual_first_difference':lost2,'open_overlap':hi2[True],'closed_overlap':hi2[False],
                'first_difference_lower':sum(l2.values())-sum(hi2.values())}}


def check(w,v):
    e,p=stage(w)
    for f,h in p['tools_sha256'].items():checked(v.parent/f,h)
    rc,log=run(v,w,e)
    n=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    if rc or not n or int(n[1])==0:raise ValueError(log)
    neg=controls(v,w,e)
    sources=[Path(__file__).resolve(),ARTICLE,Path(measured.__file__),measured.ENDPOINTS,COUNTER,COPIES,
             HERE/'coupling.rs',HERE/'continuation.rs']
    return {'strict_verified':int(n[1]),'semantic_controls':neg,'finite_example':examples(),
            'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},'tools_sha256':p['tools_sha256'],
            'inputs_sha256':{str(f.relative_to(ROOT)):sha(f) for f in sources},
            'staged_sources_sha256':{f.name:sha(f) for f in sorted(w.glob('*.rs'))}}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='measured-history-overlap-') as temp:
        result=check(Path(temp),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
