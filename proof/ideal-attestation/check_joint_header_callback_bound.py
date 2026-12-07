#!/usr/bin/env python3
"""Verify public header calibration and addressed private loss on one application law."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
from unittest.mock import patch

import check_callback_private_loss as private
import check_header_robust_calibration as public

HERE,ROOT=private.HERE,private.ROOT
ARTICLE=HERE/'joint_header_callback_bound.rs'
VECTORS=HERE/'joint_header_callback_bound_vectors.py'
MOD='joint_bound'
PINS={
    HERE/'header_robust_calibration_evidence.json':'9781817768490398a5c7f821fc4b41c73f2c4481b1bb610add08d038af5efb7a',
    HERE/'callback_private_loss_evidence.json':'7837d6751c08c02ad289b659fc8efaa59541716caca60657643e1cf2149fe2d9',
}
FRAMES=HERE/'joint_header_callback_bound_frames.rs'


def parents(v):
    for path,expected in PINS.items():
        if private.sampling.sha(path)!=expected:
            raise ValueError('different parent: '+path.name)
        data=json.loads(path.read_bytes())
        for group in ('parents_sha256','inputs_sha256'):
            for name,digest in data[group].items():
                if private.sampling.sha(ROOT/name)!=digest:
                    raise ValueError('different parent input: '+name)
        for name,digest in data['tools_sha256'].items():
            if private.sampling.sha(v.parent/name)!=digest:
                raise ValueError('different parent toolchain: '+name)



def one(args):
    copy=list(args)
    if '--num-threads' in copy:
        copy[copy.index('--num-threads')+1]='1'
    else:
        copy[1:1]=['--num-threads','1']
    return copy


def dependencies(w,v):
    strict=private.cp.strict
    with patch.object(private.cp,'strict',lambda args,base:strict(one(args),base)):
        return private.build(w,v)


def stage(work):
    entry,_=public.stage(work)
    # Both original articles name the same causal-round experiment. Include it
    # through the public article once, then attach the full private module.
    callback=private.ARTICLE.read_text()
    first='include!("causal_round_loss.rs");\n'
    if not callback.startswith(first) or callback.count(first)!=1:
        raise ValueError('different callback experiment root')
    entry.with_name('joint_addressed_projection.rs').write_text(callback[len(first):])
    target=entry.with_name(ARTICLE.name)
    shutil.copyfile(ARTICLE,target)
    with entry.open('a') as f:
        f.write('\ninclude!("joint_addressed_projection.rs");\ninclude!("'+ARTICLE.name+'");\n')
    return entry,target


def flags(w,v):
    args=private.flags(w,v)
    args[args.index('--crate-name')+1]='joint_header_callback_bound'
    return one(args)


CASES=(
    ('round','drop_unlisted_public_keys','l.with_fallback(l.history(setup)','l.total_upper(l.history(setup)'),
    ('round','credit_unreached_private_events','if !self.layer(k).active(x){0nat}','if !self.layer(k).active(x){1nat}'),
    ('round','omit_private_fallback_class','else{loc.total(cases)}',
     'else{loc.mass(cases,callback_loss::Class::LeftWithheld)+loc.mass(cases,callback_loss::Class::RightWithheld)+loc.mass(cases,callback_loss::Class::Collision)+loc.mass(cases,callback_loss::Class::DifferentQualified)}'),
    ('round','allow_timing_only_without_comparability','(self.timing_only)(k) ==> loc.comparable(cases)','true'),
    ('round','erase_partial_coverage_error','Coverage(known,totals)=>|g:PublicKey<M,A>|l.covered_allowance(g,known,totals)',
     'Coverage(known,totals)=>|g:PublicKey<M,A>|0nat'),
    ('horizon','lose_unspent_coin_multiplicity','weight(fair(self.arm.width))*self.limit(setup,k)+self.public_cap','self.limit(setup,k)+self.public_cap'),
    ('application','compare_distinct_game_samplers',',left.arm.game==right.arm.game,',','),
    ('application','drop_game_gap','let cost=left.limit(setup,n)+eps+right.limit(setup,n);','let cost=left.limit(setup,n)+right.limit(setup,n);'),
    ('application','drop_ideal_arm','let cost=left.limit(setup,n)+eps+right.limit(setup,n);','let cost=left.limit(setup,n)+eps;'),
)


def controls(w,v,entry,target):
    args=[a for a in flags(w,v) if a!='--no-cheating']
    original=target.read_text()
    results={}
    for method,name,before,after in CASES:
        if original.count(before)!=1:raise ValueError('changed negative control: '+name)
        target.write_text(original.replace(before,after))
        try:
            rc,out=private.cp.capture([*args,'--verify-only-module',MOD,'--verify-function','*'+method,entry],w,ok=False)
        finally:
            target.write_text(original)
        failure=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',out,re.M)
        if (not rc or not failure or target.name+':' not in out
            or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?\b',out,re.M)
            or re.search(r'error\[E|resource limit|rlimit|timed? ?out',out,re.I)):
            raise ValueError('control did not reach the intended proof: '+name+'\n'+out)
        results[name]=failure[1]
    return results


def vectors(w,v):
    from joint_header_callback_bound_vectors import check
    with tempfile.TemporaryDirectory(prefix='joined-header-frames-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as dest:
        exe=Path(dest)/'frames'
        private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}',
            '-L',f'dependency={v.parent}','--extern',f'joint_header_callback_bound={w}/libjoint_header_callback_bound.rlib',
            FRAMES,'-o',exe],w)
        _,out=private.cp.capture([exe],w)
    frames={}
    for line in out.strip().splitlines():
        body,n,left,right=line.split()
        frames[int(body),int(n)]=bytes.fromhex(left),bytes.fromhex(right)
    return {'ordinary_frames':out.strip().splitlines(),'finite_experiments':[check(frames,0),check(frames,3)]}


def staged_sources(directory):
    return {str(p.relative_to(directory)):private.sampling.sha(p) for p in sorted(directory.rglob('*.rs'))}


def finish(w,v,counts):
    parents(v)
    recorded=json.loads((HERE/'callback_private_loss_evidence.json').read_bytes())
    if counts!=recorded['strict_addressed_prerequisites']:raise ValueError('different addressed imports')
    entry,target=stage(w/'joint')
    args=flags(w,v)
    n=private.cp.strict([*args,'--no-cheating','--compile','--out-dir',w,entry],w)
    neg=controls(w,v,entry,target)
    live=vectors(w,v)
    inputs=(Path(__file__).resolve(),ARTICLE,VECTORS,FRAMES,Path(private.__file__),Path(public.__file__),
            private.VECTORS,private.ARTICLE,public.ARTICLE)
    return {'parents_sha256':{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):private.sampling.sha(p) for p in inputs},
            'tools_sha256':recorded['tools_sha256'],'staged_experiment_sha256':staged_sources(w/'joint'),
            'strict_addressed_prerequisites':counts,'strict_joined_article':n,
            'semantic_controls':neg,'vectors':live}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='joint-header-callback-') as temp:
        w=Path(temp);v=args.verus.resolve();parents(v)
        result=finish(w,v,dependencies(w,v))
    print(json.dumps(result,sort_keys=True,indent=2))
