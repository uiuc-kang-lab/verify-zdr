"""Replay the authenticated checkpoint to private ideal-ledger completion proof."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_ideal_port_events as events
from check_executable_observer import capture,sha,strict

HERE,ROOT = events.HERE,events.ROOT
IDEAL = HERE/'ideal_port_events_evidence.json'
APPROVED = ROOT/'proof/model-decoder/approved-checkpoint-evidence.json'
RECEIPT = ROOT/'proof/model-decoder/approved_checkpoint_receipt.rs'
ARTICLE = HERE/'checkpoint_port.rs'


def prior():
    if sha(IDEAL)!='583bd87690c63347f0b735146a5da324b87bcaea6d1a109c11ed01458d289250' or sha(APPROVED)!='6c7c253f805ba3ae2cfe2242df30631af6d6bc139a77ea5732aab6c61088c957':
        raise ValueError('changed predecessor')
    return json.loads(IDEAL.read_bytes())


def extend_boundary(b):
    for unit,addition in [('noise_nk','channel'),('client','client')]:
        with b.with_name(unit+'.rs').open('a') as out:
            out.write((HERE/f'checkpoint_port_{addition}.rs').read_text())


def stage_model(w):
    root=w/'checkpoint-producer'
    shutil.copytree(ROOT/'tee/producer/src',root,dirs_exist_ok=True)
    src=(root/'lib.rs').read_text()
    head='fn invoke(&mut self,request:&[u8],output:&mut[u8])->(completion:Completion) {'
    keep='final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape()'
    src=events.once(src,head,head[:-1]+'\n        ensures '+keep+',\n    {')
    collision=re.search(r'pub open spec fn distinct_collision<.*?\n}',RECEIPT.read_text(),re.S)
    if not collision:raise ValueError('missing checkpoint collision definition')
    src+='\n#[cfg(verus_keep_ghost)] mod checkpoint_receipt_collision { use super::*; use confined_boundary::artifact_loader::Primitives as Loader; verus! {\n'+collision[0]+'\n} }\n'
    src+=(HERE/'ideal_port_events_model.rs').read_text()
    src+='\n#[cfg(verus_keep_ghost)] pub mod checkpoint_port;\n'
    (root/'lib.rs').write_text(src)
    shutil.copyfile(ARTICLE,root/'checkpoint_port.rs')
    return root/'lib.rs'


def boundary(w,v,b):
    return strict([v,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating','--compile','--export',w/'boundary.vir',
                   '--out-dir',w,'--num-threads','4','--triggers-mode','silent',b],w)


def producer(w,v):
    args=[v,'--crate-type','lib','--crate-name','confined_producer','--no-cheating','--num-threads','2','--triggers-mode','silent',
          '-L',f'dependency={w}','--out-dir',w]
    for name,vir in [('tokenizer_std_specs','std'),('confined_inference','inference'),('confined_boundary','boundary'),('event_scheduler','events')]:
        args+=['--import',f'{name}={w}/{vir}.vir','--extern',f'{name}={w}/lib{name}.rlib']
    return args


def negatives(w,v,root):
    mod=root.with_name('checkpoint_port.rs')
    original=mod.read_text()
    cases={
        'authenticate another deployment slot':('load','&deployment[1])?','&deployment[2])?'),
        'associate a different offered digest':('admit','!confined_boundary::same_digest(&loaded.model.digest(),&digest)','false'),
        'accept a different resident binding':('admit',' || !confined_boundary::same_digest(&peer.binding,&seen.binding)',''),
        'accept a different first flight':('admit','if !policy::same_bytes(&first,&flights[0])','if false'),
        'construct from different model bytes':('admit','Producer::from_authenticated(&loaded.model,cache,buffers,cancelled)','Producer::new(&[],cache,buffers,cancelled)'),
        'invoke the producer on another input':('invoke','self.producer.invoke(request,output)','self.producer.invoke(&[],output)'),
        'discard the origin of qualified records':('qualified','self.bound() && crate::allowed','crate::allowed'),
        'discard checkpoint collisions':('history','=>collision::<L>(source.loaded().after().skip(source.loaded().before().len() as int),selected)', '=>false'),
    }
    out={}
    for name,(func,old,new) in cases.items():
        mod.write_text(events.once(original,old,new))
        try:
            base=[f for f in producer(w,v) if f!='--no-cheating']
            rc,log=capture([*base,'--verify-only-module','checkpoint_port','--verify-function','*'+func,root],w,ok=False)
        finally:
            mod.write_text(original)
        diagnostic=re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)\n',log,re.M)
        site=re.search(r'(?:-->|:::) [^\n]*checkpoint_port\.rs:\d+:',log)
        if (rc==0 or not site or not diagnostic or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'(timed? ?out|resource limit|error\[E)',log,re.I)):
            raise ValueError('missing expected semantic failure for '+name+'\n'+log)
        out[name]=sorted(set(diagnostic))
    return out


def tree(path):
    return {str(p.relative_to(path)):sha(p) for p in sorted(path.rglob('*.rs'))}


def run(w,v):
    pred=prior()
    for p,h in (pred['inputs_sha256']|json.loads(APPROVED.read_bytes())['inputs_sha256']).items():
        if sha(ROOT/p)!=h: raise ValueError('changed predecessor source '+p)
    b,s=events.stage(w)
    if tree(b.parent)!=pred['staged_boundary'] or tree(s.parent)!=pred['staged_scheduler']:
        raise ValueError('staged boundary or ledger differs from verified predecessor')
    extend_boundary(b)
    counts=events.model_export(w,v)
    counts['boundary']=boundary(w,v,b)
    counts['scheduler']=strict([*events.flags(w,v),'--no-cheating','--compile','--export',w/'events.vir',s],w)
    root=stage_model(w)
    counts['producer_and_checkpoint_ports']=strict([*producer(w,v),root],w)
    return report(w,v,b,s,root,counts,negatives(w,v,root))


def report(w,v,b,s,root,counts,controls):
    files=[Path(__file__).resolve(),ARTICLE,HERE/'checkpoint_port_channel.rs',HERE/'checkpoint_port_client.rs',
           HERE/'check_ideal_port_events.py',HERE/'ideal_port_events_model.rs',RECEIPT,ROOT/'tee/producer/src/lib.rs',
           ROOT/'tee/producer/src/startup.rs',ROOT/'tee/boundary/src/artifact_loader.rs',ROOT/'tee/boundary/src/client.rs']
    return {'parents_sha256':{str(p.relative_to(ROOT)):sha(p) for p in (IDEAL,APPROVED)},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in sorted(files)},
            'staged_boundary':tree(b.parent),'staged_scheduler':tree(s.parent),'staged_producer':tree(root.parent),
            'verified':counts,'semantic_controls':controls,
            'tools_sha256':{n:sha(v.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')},
            'scope':'Source composition for a fixed public byte string approved in the policy model slot. '
                    'Each qualified private event exposes the actual authenticated loader suffix and the pre-invocation producer. '
                    'The model identity or an explicit hash collision holds across arbitrary shared ledger histories. '
                    'Primitive implementations, native arithmetic, platform attestation and release identity retain their own premises.'}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='checkpoint-ports-') as tmp:
        data=run(Path(tmp),args.verus.resolve())
    print(json.dumps(data,sort_keys=True,indent=2))
