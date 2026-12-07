#!/usr/bin/env python3
"""Verify the public header and actual ordinary callback observations in a single product."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_paired_length_release as header
import check_recorded_producer_agreement as callbacks

HERE, ROOT = header.HERE, header.ROOT
ARTICLE = HERE / 'recorded_header_agreement.rs'
PARENTS = {
    HERE/'paired_length_release_evidence.json': '1cd3b3500d7a6954fc02ce414f9321c2197ae0b93896f0251ea71705dce5845e',
    HERE/'recorded_producer_agreement_evidence.json': 'fdf3e50457f76f110875c5fd953798eccce7a5ceca0a0865aeef7e845dfb2a2d',
}
MOD = 'checkpoint_port::registered_checkpoint::recorded_header_agreement'


def stage(w,v):
    a,b=(header.original(p,h) for p,h in PARENTS.items())
    for parent in (a,b):
        if any(header.sha(v.parent/n)!=h for n,h in parent['tools_sha256'].items()):
            raise ValueError('different verifier toolchain')
    callbacks.prerequisites(v)
    bound,sched,producer,public,cut=header.stage(w,v)
    for path,key in [(bound,'boundary'),(sched,'scheduler'),(producer,'producer'),(public,'public_scheduler')]:
        if header.tree(path.parent)!=a['staged_'+key]:
            raise ValueError('different public-header parent staging: '+key)
    reference=w/'callback-reference'
    reference.mkdir()
    rb,rs,rp,lib=callbacks.stage(reference,v)
    for path,key in [(rb,'boundary'),(rs,'scheduler'),(rp,'producer')]:
        if header.tree(path.parent)!=b['staged_'+key]:
            raise ValueError('different recorded callback parent staging: '+key)
    if any(header.sha(lib.with_name(n))!=h for n,h in b['staged_model_sha256'].items()):
        raise ValueError('different recorded callback inference')
    callbacks.extend_producer(producer)
    callbacks.extend_handler(bound,sched,producer)
    if header.tree(bound.parent)!=b['staged_boundary']:
        raise ValueError('different recorded handler contract')
    proof=cut.with_name(ARTICLE.name)
    shutil.copyfile(ARTICLE,proof)
    with cut.parent.with_suffix('.rs').open('a') as f:
        f.write('\npub mod recorded_header_agreement;\n')
    # The two entry points retain their executable bodies. Export an additional
    # erased consequence, obtained from exactly the Step and Pending they used.
    text=cut.read_text()
    text=header.once(text,'        real::classified_at(old(reg),final(reg),out.2@,held.pending().claim().source),',
        '''        real::classified_at(old(reg),final(reg),out.2@,held.pending().claim().source),
        super::recorded_header_agreement::joined(old(reg),out.2@,out.1,held,context),''')
    text=header.once(text,'    (source,target,Ghost(step))','''    proof {
        super::recorded_header_agreement::compare(old(reg),reg,step,snapshot,saved,context);
    }
    (source,target,Ghost(step))''')
    text=header.once(text,'                &&& t.valid() && t.owner()==seat.owner()',
        '''                &&& super::recorded_header_agreement::joined(old(registry),step,target,held,Some(t))
                &&& t.valid() && t.owner()==seat.owner()''')
    cut.write_text(text)
    return bound,sched,producer,public,lib,cut,proof


def libraries(w,v,b,s,ss,lib):
    flags=callbacks.scheduled.fixed.arguments(v,w)
    counts={}
    for name,entry in [('std',ROOT/'proof/stdlib/src/lib.rs'),('inference',lib)]:
        extra=['--no-cheating'] if name=='inference' else []
        counts[name]=callbacks.cp.strict(header.one([*flags[name],*extra,'--compile','--export',w/(name+'.vir'),'--out-dir',w,entry]),w)
    base=[v,'--crate-type','lib','--no-cheating','--num-threads','1','--triggers-mode','silent','--out-dir',w,'--compile']
    counts['boundary']=callbacks.cp.strict([*base,'--rlimit','150','--crate-name','confined_boundary','--export',w/'boundary.vir',b],w)
    counts['scheduler']=callbacks.cp.strict(header.one([*callbacks.cp.events.flags(w,v),'--no-cheating','--compile','--export',w/'events.vir',s]),w)
    counts['joint_environment']=callbacks.cp.strict([*base,'--crate-name','joint_environment','--export',w/'joint.vir',header.model.real.JOINT],w)
    counts['scheduled_source']=callbacks.cp.strict(header.one([*header.schedule.sched_flags(w,v),'--no-cheating','--compile','--export',w/'source.vir',ss]),w)
    return counts


def controls(w,v,p,cut,proof):
    sync='let same=clear_polls(seen)==clear_polls(claim.decisions);'
    match_header='&& header::public_match(t,step.grant,before.ledger().base().view().entries()[step.grant.seat() as int].live().rsend.unwrap().wire) ==> {'
    checks=[
        ('ignore differing observed callback outcomes',proof,MOD,'compare',sync,'let same=true;'),
        ('treat two uncancelled invocations as actually cancelled',proof,MOD,'compare',
         'let both_cancelled=!clear_polls(seen) && !clear_polls(claim.decisions);',
         'let both_cancelled=clear_polls(seen) && clear_polls(claim.decisions);'),
        ('ignore a possible selected-checkpoint collision',proof,MOD,'compare',
         'same ==> exact || conflict','same ==> exact'),
        ('use the length of another public header',proof,MOD,'compare',match_header,'==> {'),
        ('ignore aligned true inputs and output capacities',proof,MOD,'compare',
         '&& recorded::common_inputs(e,claim,held.seat().owner()) ==> {','==> {'),
        ('attach a completion to the post-delivery registry witness',cut,header.MOD,'collect',
         '::compare(old(reg),reg,step,snapshot,saved,context);','::compare(reg,reg,step,snapshot,saved,context);'),
        ('hash the length header in the joined client receipt',cut,header.MOD,'resume',
         '+effects::frame(H::digest(t.emitted().skip(4))@)\n                &&& shared::relayed_owner',
         '+effects::frame(H::digest(t.emitted())@)\n                &&& shared::relayed_owner'),
    ]
    results={}
    args=[a for a in header.one(header.flags(w,v)) if a!='--no-cheating']
    for name,source,module,method,pattern,replacement in checks:
        old=source.read_text()
        source.write_text(header.once(old,pattern,replacement))
        try:
            rc,out=callbacks.cp.capture([*args,'--verify-only-module',module,'--verify-function',method,p],w,ok=False)
        finally:
            source.write_text(old)
        why=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',out,re.M)
        if (not rc or not why or source.name+':' not in out
            or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?\b',out,re.M)
            or re.search(r'error\[E|resource limit|rlimit|timed? ?out',out,re.I)):
            raise ValueError('expected semantic rejection for '+name+'\n'+out)
        results[name]=why[1]
    return results


def report(v,b,s,p,ss,lib,counts,negative):
    paths=[Path(__file__).resolve(),ARTICLE,Path(header.__file__),Path(callbacks.__file__)]
    return {
        'parents_sha256':{str(path.relative_to(ROOT)):digest for path,digest in PARENTS.items()},
        'inputs_sha256':{str(path.relative_to(ROOT)):header.sha(path) for path in paths},
        'tools_sha256':{name:header.sha(v.parent/name) for name in ('verus','rust_verify','vstd.vir','z3')},
        'staged_boundary':header.tree(b.parent),'staged_scheduler':header.tree(s.parent),
        'staged_producer':header.tree(p.parent),'staged_public_scheduler':header.tree(ss.parent),
        'staged_model_sha256':{n:header.sha(lib.with_name(n)) for n in ('lib.rs','generation_verified.rs','generation.rs','text.rs')},
        'verified':counts,'semantic_controls':negative,
        'entry_points':['checkpoint_port::registered_checkpoint::paired_length_release::collect',
                        'checkpoint_port::registered_checkpoint::paired_length_release::resume'],
    }


def check(w,v):
    b,s,p,ss,lib,cut,proof=stage(w,v)
    counts=libraries(w,v,b,s,ss,lib)
    counts['producer_and_joined_callbacks']=callbacks.cp.strict(header.one([*header.flags(w,v),'--compile',p]),w)
    return report(v,b,s,p,ss,lib,counts,controls(w,v,p,cut,proof))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='recorded-header-agreement-') as directory:
        result=check(Path(directory),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
