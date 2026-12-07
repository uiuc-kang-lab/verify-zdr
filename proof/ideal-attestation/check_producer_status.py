#!/usr/bin/env python3
"""Verify complete production status and poll count for a recorded cancellation schedule."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NOISE = ROOT / 'proof/noise-packets'
sys.path.insert(0, str(NOISE))
import check_scheduled_external as scheduled

fixed = scheduled.fixed
GEN = HERE/'producer_status_generation.rs'
TEXT = HERE/'producer_status_text.rs'
MODEL = HERE/'producer_status.rs'
PARENT = NOISE/'scheduled_external_evidence.json'
PIN = '88470ceca7f4e516c2d011fa88e323080030df8d02ba06d69a1622478a9c2baa'
once = scheduled.once


def strengthen(s, name, clause):
    start = s.index('fn '+name+'<')
    marker = s.index('    ensures ', start)
    return s[:marker]+'    ensures '+clause+',\n        '+s[marker+len('    ensures '):]


def stage(w):
    fixed.check_hash(PARENT,PIN)
    parent=json.loads(PARENT.read_bytes())
    for n,h in parent['inputs_sha256'].items():fixed.check_hash(ROOT/n,h)
    _,prod,lib=scheduled.stage(w)
    for n,h in parent['staged_sha256'].items():fixed.check_hash(w/n,h)
    gener=lib.with_name('generation_verified.rs')
    s=gener.read_text()
    s=once(s,'ensures match result { Ok(token) => token < VOCAB',
           'ensures result.is_ok()==finite_scores(scores@),\n        match result { Ok(token) => token < VOCAB')
    s=once(s,'forall|j:int| 0 <= j < i ==> !kernels::nan_bits(scores@[j].to_bits_spec()),',
           '''forall|j:int| 0 <= j < i ==> !kernels::nan_bits(scores@[j].to_bits_spec()),
            forall|j:int| 0 <= j < i ==> ((#[trigger] scores@[j]).to_bits_spec() & 0x7fff_ffffu32)<0x7f80_0000u32,''')
    expected='''generation_decision(old(decoder).model_weights(),prompt@,old(decoder).limit(),
                old(output).len() as nat,old(logits).len() as nat,options.max_new_tokens,old(cancelled).plan().unwrap(),old(cancelled).issued().len())'''
    clause='old(cancelled).plan().is_some() ==> '+expected+'==(generated_result(result,final(cancelled).state()),final(cancelled).issued().len())'
    for name in ('generate_scheduled','run_scheduled'):s=strengthen(s,name,clause)
    begin=s.index('fn run_scheduled<');top=s[:begin];s=s[begin:]
    s=once(s,'    let capacity=decoder.capacity();','    let ghost plan=old(cancelled).plan().unwrap();\n    let ghost want='+expected+';\n    let capacity=decoder.capacity();')
    s=s.replace('proof {cancelled.chain(prior,*old(cancelled));}','proof {cancelled.chain(prior,*old(cancelled));actual_poll(prior,*cancelled,stop);}')
    s=once(s,'invariant cancelled.seen().len()==old(cancelled).seen().len()+1+p,',
           '''invariant old(cancelled).plan().is_some() ==> want==prefill(weights,prompt@,capacity as int,options.max_new_tokens,plan,cancelled.issued().len(),p as nat),
            cancelled.seen().len()==old(cancelled).seen().len()+1+p,''')
    s=once(s,'invariant cancelled.seen().len()==old(cancelled).seen().len()+1+prompt.len()+2*generated,',
           '''invariant old(cancelled).plan().is_some() ==> want==emit(weights,prompt@,capacity as int,options.max_new_tokens,plan,cancelled.issued().len(),generated as nat),
            cancelled.seen().len()==old(cancelled).seen().len()+1+prompt.len()+2*generated,''')
    s=once(s,'    while p<prompt.len()\n        invariant old(cancelled).plan().is_some()',
           '    proof { reveal(prefill); }\n    while p<prompt.len()\n        invariant old(cancelled).plan().is_some()')
    s=once(s,'    let mut generated=0usize;', '    proof {reveal(prefill);reveal(emit);}\n    let mut generated=0usize;')
    needle='        let ghost prior=*cancelled;'
    parts=s.split(needle)
    if len(parts)!=5:raise ValueError('expected four scheduled polls')
    s=parts[0]+needle+parts[1]
    for ordinal,suffix in enumerate(parts[2:],1):
        fn='prefill' if ordinal==1 else 'emit'
        s+='        proof {reveal('+fn+');}\n'+needle+suffix
    goal=expected.replace('old(cancelled).plan().unwrap()','plan')
    s=s.replace('let ghost plan=old(cancelled).plan().unwrap();','let ghost plan=match old(cancelled).plan(){Some(t)=>t,None=>Seq::empty()};')
    s=once(s,'let ghost want='+expected,'let ghost want='+goal)
    s=s.replace('invariant old(cancelled).plan().is_some() ==> want==',
                'invariant old(cancelled).plan().is_some() ==> plan==old(cancelled).plan().unwrap(),\n            want=='+goal+',\n            old(cancelled).plan().is_some() ==> want==')
    after='proof {cancelled.chain(prior,*old(cancelled));actual_poll(prior,*cancelled,stop);}'
    pieces=s.split(after)
    if len(pieces)!=5:raise ValueError('expected four poll checks')
    s=pieces[0]+after+pieces[1]
    for ordinal,suffix in enumerate(pieces[2:],1):
        assertions="""
        proof { if old(cancelled).plan().is_some(){
            assert(prior.plan()==Some(plan));
            assert(stop==(at(plan,prior.issued().len())!=Some(false)));
            assert(cancelled.issued().len()==prior.issued().len()+1);
            MODE
        }}"""
        if ordinal==1:
            step='prefill(weights,prompt@,capacity as int,options.max_new_tokens,plan,prior.issued().len(),p as nat)'
            extra='assert(want=='+step+'); assert(if stop {want==stopped(plan,prior.issued().len())} else {want==prefill(weights,prompt@,capacity as int,options.max_new_tokens,plan,cancelled.issued().len(),p as nat+1)});'
        elif ordinal==2:
            step='emit(weights,prompt@,capacity as int,options.max_new_tokens,plan,prior.issued().len(),generated as nat)'
            extra='assert(want=='+step+'); assert(stop ==> want==stopped(plan,prior.issued().len())); assert(!stop && !finite_scores(logits@) ==> want==(Verdict::Rejected,cancelled.issued().len()));'
        else:
            extra=''
        s+=after+assertions.replace('MODE',extra)+suffix
    gener.write_text(top+s+'\n#[cfg(verus_keep_ghost)] use crate::scheduled_external_polls::authorized_at;\n'+GEN.read_text())
    wrapper=lib.with_name('generation.rs')
    s=strengthen(wrapper.read_text(),'generate_scheduled_checked',
                 clause.replace('generation_decision(','crate::generation_verified::generation_decision(').replace('generated_result(','crate::generation_verified::generated_result('))
    wrapper.write_text(s)
    path=lib.with_name('text.rs')
    s=path.read_text()
    clause='''old(cancelled).plan().is_some() ==> text_decision(old(decoder).model_weights(),
            tokenizer::verified_format::system_bytes(system),user.spec_bytes(),old(buffers).shape(),old(decoder).limit(),
            limits,options.max_new_tokens,old(output).len() as nat,old(cancelled).plan().unwrap(),old(cancelled).issued().len())
            ==(text_result(result,final(cancelled).state()),final(cancelled).issued().len())'''
    for name in ('chat_scheduled_checked','run_scheduled_checked'):s=strengthen(s,name,clause)
    path.write_text(s+'\n#[cfg(verus_keep_ghost)] use crate::generation_verified as gv;\n'+TEXT.read_text())
    s=prod.read_text()
    start=s.index("impl<'a,S:NextPoll> ScheduledProducer")
    before=s[:start];s=s[start:]
    clause='''old(self).polls().plan().is_some() ==> predicted(old(self).weights(),old(self).shape(),request@,old(output).len() as nat,
                old(self).polls().plan().unwrap(),old(self).polls().issued().len())==(returned(completion,final(self).polls().state()),final(self).polls().issued().len()),'''
    s=once(s,'ensures final(self).polls().follows','ensures '+clause+'\n            final(self).polls().follows')
    s=once(s,'ensures final(self).ready(),final(output).len()==old(output).len(),','ensures '+clause.replace('returned(completion,','returned(c,')+'\n            final(self).ready(),final(output).len()==old(output).len(),')
    prod.write_text(before+s+'\n#[cfg(verus_keep_ghost)] use confined_inference::generation_verified as gv;\n'+MODEL.read_text())
    return prod,lib


def dependencies(w,v):
    ex=w/'exports';ex.mkdir(exist_ok=True)
    a=fixed.arguments(v,ex)
    def export(name,src):
        strict=[] if name=='std' else ['--no-cheating']
        return fixed.strict([*a[name],*strict,'--compile','--export',ex/(name+'.vir'),'--out-dir',ex,src],w)
    return a,export


def runtime(w,v,weights,prod,lib):
    native=w/'native'; native.mkdir()
    common=['rustc','--edition=2021','-C','opt-level=2','-L',f'dependency={v.parent}',
            '-L',f'dependency={native}','--extern',f'vstd={v.parent}/libvstd.rlib']
    def dep(name):
        return ['--extern',f'{name}={native}/lib{name}.rlib']
    inf='confined_inference';bd='confined_boundary';owner='confined_producer'
    for name,src,flags in ((bd,ROOT/'tee/boundary/src/lib.rs',[]),
                      (inf,lib,['--cfg','feature="decoder"','--cfg','feature="tokenizer"']),
                      (owner,prod,dep(bd)+dep(inf))):
        fixed.capture([*common,'--crate-name',name,'--crate-type','rlib','--out-dir',native,*flags,src],w)
    binary=native/'status-vectors'
    fixed.capture([*common,*dep(owner),*dep(inf),*dep(bd),HERE/'producer_status_vectors.rs','-o',binary],w)
    with weights.open('rb') as stream:
        actual=hashlib.file_digest(stream,'sha256').hexdigest()
    if actual!=fixed.EXPECTED_MODEL:raise ValueError('checkpoint changed')
    _,line=fixed.capture([binary,weights],w)
    if not line.strip().startswith('9 paired source/scheduled runs, Hello in '):
        raise ValueError(line)
    return {'checkpoint_sha256':actual,'paired_runs':line.strip()}


def controls(w,v,a,prod,lib):
    checks=[
        ('treat first continuation as cancellation','generation_verified','run_scheduled',lib,
         lib.with_name('generation_verified.rs'),'else if at(plan,i)!=Some(false){stopped(plan,i)}\n    else if maximum==0',
         'else if at(plan,i)==Some(false){stopped(plan,i)}\n    else if maximum==0'),
        ('skip the second poll after emitting a token','generation_verified','run_scheduled',lib,
         lib.with_name('generation_verified.rs'),'else {emit(weights,prompt,limit,maximum,plan,i+2,g+1)}',
         'else {emit(weights,prompt,limit,maximum,plan,i+1,g+1)}'),
        ('allow an infinite score in token selection','generation_verified','first_max',lib,
         lib.with_name('generation_verified.rs'),'if (bits & 0x7fff_ffffu32) >= 0x7f80_0000u32',
         'if (bits & 0x7fff_ffffu32) > 0x7f80_0000u32'),
        ('replace true output capacity in rendering','text','run_scheduled_checked',lib,
         lib.with_name('text.rs'),'let capacity=if output<limits.max_output_bytes{output}else{limits.max_output_bytes as nat};',
         'let capacity=limits.max_output_bytes as nat;'),
        ('accept missing source decision as an authorized cancellation',None,'compare',prod,prod,
         'if phase==Phase::Missing{gv::Verdict::Unavailable}else{gv::Verdict::Cancelled}',
         'if phase==Phase::Missing{gv::Verdict::Cancelled}else{gv::Verdict::Cancelled}'),
    ]
    result={}
    for name,module,fn,entry,target,old,new in checks:
        flags=a['inference' if module else 'producer']
        mode=['--verify-only-module',module] if module else ['--verify-root']
        result[name]=scheduled.rejection(w,entry,target,[*flags,*mode,'--verify-function','*'+fn],old,new)
    return result


def check(w,v,weights):
    parent=json.loads(PARENT.read_bytes())
    for name,digest in parent['tools_sha256'].items():fixed.check_hash(v.parent/name,digest)
    prod,lib=stage(w)
    a,export=dependencies(w,v)
    counts={n:export(n,p) for n,p in [('std',ROOT/'proof/stdlib/src/lib.rs'),('boundary',ROOT/'tee/boundary/src/lib.rs'),('inference',lib),('producer',prod)]}
    negative=controls(w,v,a,prod,lib)
    erased=runtime(w,v,weights,prod,lib)
    files=[Path(__file__).resolve(),GEN,TEXT,MODEL,HERE/'producer_status_vectors.rs',Path(scheduled.__file__),Path(fixed.__file__),
           ROOT/'src/generation_verified.rs',ROOT/'src/generation.rs',ROOT/'src/text.rs',ROOT/'tee/producer/src/lib.rs',
           ROOT/'tee/boundary/src/records.rs',ROOT/'src/tokenizer_utf8.rs',ROOT/'src/tokenizer_format.rs',ROOT/'src/tokenizer_encode.rs',
           ROOT/'src/tokenizer_decode.rs',ROOT/'src/kernels.rs',ROOT/'src/decoder.rs']
    return {'verified':counts,'semantic_controls':negative,'erased':erased,'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},
            'inputs_sha256':{str(p.relative_to(ROOT)):fixed.sha(p) for p in files},
            'staged_sha256':{str(p.relative_to(w)):fixed.sha(p) for p in (prod,lib,lib.with_name('generation_verified.rs'),lib.with_name('generation.rs'),lib.with_name('text.rs'))},
            'tools_sha256':parent['tools_sha256']}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights',type=Path,required=True)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='producer-status-') as temp:
        result=check(Path(temp),args.verus.resolve(),args.weights.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
