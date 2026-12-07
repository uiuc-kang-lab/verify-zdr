#!/usr/bin/env python3
"""Verify exact source work in the addressed origin filter and its aggregate bounds."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_public_origin as origin
from check_executable_observer import capture,sha,strict

HERE,ROOT=origin.HERE,origin.ROOT
PREVIOUS=HERE/'public_origin_evidence.json'
BYTES=HERE/'public_origin_cost_bytes.rs'
ARTICLE=HERE/'public_origin_cost.rs'
once=origin.resident.once


def instrument_policy(path):
    text=path.read_text()
    start=text.index('pub fn same_bytes(left:')
    end=text.index('pub open spec fn approved(',start)
    original=text[start:end]
    metered=once(original,'pub fn same_bytes(', 'pub fn metered_same_bytes(')
    metered=once(metered,'-> (equal: bool)','-> (out:(bool,Ghost<nat>))')
    metered=once(metered,'ensures equal <==> left@ == right@,',
                 'ensures out.0==(left@==right@),out.1@==compared_pairs(left@,right@),')
    metered=once(metered,'    if left.len()', '    let ghost mut pairs:nat=0;\n    if left.len()')
    metered=once(metered,'if left.len() != right.len() { return false; }','if left.len() != right.len() { return (false,Ghost(pairs)); }')
    metered=once(metered,'invariant i <= left.len()', 'invariant pairs==i, i <= left.len()')
    metered=once(metered,'        if left[i] != right[i] { return false; }','''        proof { pairs=pairs+1; }
        if left[i] != right[i] {
            proof {first_comparison_count(left@,right@,i as int);}
            return (false,Ghost(pairs));
        }''')
    metered=once(metered,'    true\n}', '    (true,Ghost(pairs))\n}')
    wrapper=original[:original.index('    if left.len()')]+'    metered_same_bytes(left,right).0\n}\n\n'
    path.write_text(text[:start]+wrapper+metered+text[end:]+'\n'+BYTES.read_text())


def stage(work):
    if sha(PREVIOUS)!='19aa4881739ef587b18ba19ac790684bf239c3d3665276b3fc20c49e3127fcb9':raise ValueError('changed public filter evidence')
    old=json.loads(PREVIOUS.read_bytes())
    for n,digest in old['inputs_sha256'].items():
        if sha(ROOT/n)!=digest:raise ValueError('changed filter source '+n)
    b,s=origin.stage(work)
    instrument_policy(b.with_name('policy.rs'))
    instrument_history(s)
    return b,s


def instrument_history(s):
    h=s.with_name('flight_history.rs');text=h.read_text()
    for old,new in [
        ('    public_records:Vec<PublicRecord>,','    origin_cost:Ghost<OriginWork>,\n    public_records:Vec<PublicRecord>,'),
        ('public_records:Vec::new(),','origin_cost:Ghost(OriginWork::zero()),public_records:Vec::new(),'),
        ('        &&& consistent(self.public_records@,self.applications())',
         '        &&& self.origin_work()==origin_total(self.applications())\n        &&& consistent(self.public_records@,self.applications())'),
        ('let verdict=before_receive(&self.public_records,call,&input);','''let (verdict,charged)=before_receive(&self.public_records,call,&input);
        proof { self.origin_cost=Ghost(self.origin_work().plus(charged@)); }'''),
        ('            append_public(snapshot,prior,next,entry);','''            assert(next.drop_last() =~= prior);
            assert(seen =~= public_sends(prior));
            assert(charged@==call_work(public_sends(prior),call,operand));
            append_public(snapshot,prior,next,entry);'''),
        ('wire:&[u8])->(out:Origin)\n    ensures out==scan',
         '''wire:&[u8])->(out:(Origin,Ghost<OriginWork>))
    ensures out.1@.visits==prefix.len(),out.1@.comparisons==scan_comparisons(prefix@.map(|_:int,v:PublicRecord| emitted(&v)),receiver,wire@),
        out.0==scan'''),
        ('    let mut result=Origin::Missing;', '''    let ghost mut visits:nat=0;
    let ghost mut pairs:nat=0;
    let mut result=Origin::Missing;'''),
        ('invariant i<=prefix.len(), tape.len()==prefix.len(),',
         'invariant visits==i,pairs==scan_comparisons(tape.take(i as int),receiver,wire@),i<=prefix.len(), tape.len()==prefix.len(),'),
        ('        let mut hit=false;', '''        proof { visits=visits+1; }
        let ghost mut charge:nat=0;
        let mut hit=false;'''),
        (' && confined_boundary::policy::same_bytes(&s.bytes,wire);',''' && {
                let (same,count)=confined_boundary::policy::metered_same_bytes(&s.bytes,wire);
                proof {charge=count@;}
                same
            };'''),
        ('        assert(hit==candidate(tape[i as int],receiver,wire@));','''        assert(hit==candidate(tape[i as int],receiver,wire@));
        assert(charge==row_comparisons(tape[i as int],receiver,wire@));
        proof {pairs=pairs+charge;}'''),
        ('    result\n}\nfn before_receive', '    (result,Ghost(OriginWork{visits,comparisons:pairs}))\n}\nfn before_receive'),
        ('operand:&In)->(out:Option<Origin>)\n    ensures out==match',
         '''operand:&In)->(out:(Option<Origin>,Ghost<OriginWork>))
    ensures out.1@==call_work(prefix@.map(|_:int,v:PublicRecord| emitted(&v)),receiver,*operand),out.0==match'''),
        ('if receiver.session==0 => Some(predicts(prefix,receiver,w)),','if receiver.session==0 => {let (v,c)=predicts(prefix,receiver,w);(Some(v),c)},'),
        ('(Input::InitiatorReceive,In::ReceiveResponse(w)) => Some(predicts(prefix,receiver,w)),\n        _=>None,',
         '(Input::InitiatorReceive,In::ReceiveResponse(w)) => {let (v,c)=predicts(prefix,receiver,w);(Some(v),c)},\n        _=>(None,Ghost(OriginWork::zero())),'),
    ]:
        text=once(text,old,new)
    h.write_text(text+'\n'+ARTICLE.read_text())
    for path,typename,child,top in [
        (s.with_name('first_read_pool.rs'),'ReadPool<G,P>','history',False),
        (s.with_name('flight_sessions.rs'),'Sessions<G,P>','readers',False),
        (s,'Scheduler<G,P,H>','sessions',True)
    ]:
        m='first::flight_history' if top else 'flight_stream::flight_history'
        types='G:TrafficOracle,P:PublicProjection,H:Digest' if top else 'G:HandshakeOracle,P:PublicProjection'
        where='where G::Reply:SecondReply' if top else ''
        with path.open('a') as f:
            f.write(f'''
verus! {{
impl<{types}> {typename} {where} {{
    pub closed spec fn origin_work(&self)->{m}::OriginWork {{self.{child}.origin_work()}}
    pub proof fn origin_work_bound(&self)
        requires self.valid(),
        ensures self.origin_work()=={m}::origin_total(self.applications()),
            self.origin_work().visits<=self.applications().len()*self.applications().len(),
            self.origin_work().comparisons<=self.applications().len()*{m}::incoming_bytes(self.applications()),
    {{self.{child}.origin_work_bound();}}
}}
}}
''')


def flags(work,verus):
    base=[verus,'--crate-type','lib','--num-threads','4','--out-dir',work,'--triggers-mode','silent']
    return [*base,'--crate-name','confined_boundary'],[*base,'--crate-name','origin_scheduler',
        '--import',f'confined_boundary={work}/boundary.vir','--extern',f'confined_boundary={work}/libconfined_boundary.rlib']


def controls(work,verus,b,s):
    boundary,scheduler=flags(work,verus)
    policy=b.with_name('policy.rs');history=s.with_name('flight_history.rs')
    h='flight_sessions::first_read_pool::flight_stream::flight_history'
    tests=[
        ('skip comparing the mismatching pair',b,policy,boundary,'policy','metered_same_bytes',
         'return (false,Ghost(pairs));\n        }','return (false,Ghost((pairs-1) as nat));\n        }'),
        ('count a length mismatch as a compared pair',b,policy,boundary,'policy','metered_same_bytes',
         'if left.len() != right.len() { return (false,Ghost(pairs)); }','if left.len() != right.len() { return (false,Ghost(1nat)); }'),
        ('miss a visited public row',s,history,scheduler,h,'predicts',
         'proof { visits=visits+1; }','proof { visits=visits+0; }'),
        ('ignore an eligible ciphertext byte comparison',s,history,scheduler,h,'predicts',
         'proof {charge=count@;}','proof {charge=0;}'),
        ('reverse the public address short circuit',s,history,scheduler,h,'predicts',
         'hit=opposite && s.call.context==receiver.context && {','hit=opposite && s.call.context!=receiver.context && {'),
        ('drop a forwarded query from the cumulative meter',s,history,scheduler,h,'*application',
         'self.origin_cost=Ghost(self.origin_work().plus(charged@));','self.origin_cost=Ghost(self.origin_work());'),
        ('claim just B byte comparisons across receives',s,history,scheduler,h,'aggregate_bound',
         'origin_total(rows).comparisons<=rows.len()*incoming_bytes(rows)','origin_total(rows).comparisons<=incoming_bytes(rows)'),
    ]
    out={}
    for name,root,path,opts,module,method,old,new in tests:
        original=path.read_text()
        path.write_text(once(original,old,new))
        try:
            rc,log=capture([*opts,'--verify-only-module',module,'--verify-function',method,root],work,ok=False)
        finally:
            path.write_text(original)
        reason=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied[^\n]*)$',log,re.M)
        if (not rc or not reason or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
            or re.search(r'timed out|rlimit|resource limit|error\[E',log,re.I)):
            raise ValueError('unexpected mutation outcome: '+name+'\n'+log)
        out[name]=reason[1]
    return out


def report(b,s,counts,mutations,erased,verus):
    inputs=[PREVIOUS,BYTES,ARTICLE,Path(__file__).resolve(),Path(origin.__file__),ROOT/'tee/boundary/src/policy.rs',
            HERE/'public_origin.rs',HERE/'public_origin_vectors.rs',HERE/'traffic_backend_history.rs']
    return {'verified':counts,'semantic_controls':mutations,'erased':erased,
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            'staged_boundary':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'staged_scheduler':{str(p.relative_to(s.parent)):sha(p) for p in sorted(s.parent.rglob('*.rs'))},
            'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


def check(work,verus):
    for n,digest in json.loads(PREVIOUS.read_bytes())['tools_sha256'].items():
        if sha(verus.parent/n)!=digest:raise ValueError('changed verification tool '+n)
    b,s=stage(work)
    boundary,scheduler=flags(work,verus)
    counts={'boundary':strict([*boundary,'--no-cheating','--compile','--export',work/'boundary.vir',b],work),
            'scheduler':strict([*scheduler,'--no-cheating',s],work)}
    return report(b,s,counts,controls(work,verus,b,s),origin.runtime(work,verus,b,s),verus)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory() as tmp:
        result=check(Path(tmp),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
