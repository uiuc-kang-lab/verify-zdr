"""Reify each CPU's own three words as literal public tuples and EOF flags."""
import hashlib
import json

CASES=('after_header','after_receipt','eof_after_header')
ARMS=(('max','max_arm'),('cortex-a53','a53_arm'))
FIELDS=('header','receipt','eof')
KINDS=('read','write','available','halfclose','eof')


def require(ok,message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()


def recover(record):
    require(set(record['profiles'])=={arm for arm,_ in ARMS},'wrong measured CPU arms')
    words={}
    for cpu,_ in ARMS:
        group={}
        for name in CASES:
            row=record['profiles'][cpu][name]
            trace=record['traces'][row['trace_sha256']]
            require(digest(canonical(trace))==row['trace_sha256'],'changed chronological report')
            ended=set()
            word=[]
            for lane,kind,wire,count in trace:
                data=bytes.fromhex(wire)
                require(lane in (0,1) and kind in KINDS and (kind=='available' or count==0)
                        and (kind in ('read','write'))==bool(data),'invalid socket observation')
                terminal=kind=='eof' and 1-lane in ended
                if kind=='eof':
                    require(lane not in ended,'duplicate peer EOF')
                    ended.add(lane)
                word.append(((lane,kind,data,count),terminal))
            require(len(word)==row['events'] and [i for i,(_,terminal) in enumerate(word,1) if terminal]==[len(word)],
                    'different pair-EOF projection')
            group[name]=tuple(word)
        words[cpu]=group
    return words


def block(items):
    return 'seq!['+','.join(items)+']'


def article(words):
    # Interning shares definitions, never replaces equality by a hash. All
    # observer tests in the resulting theorem receive the actual tuple fields.
    ops=sorted({op for group in words.values() for word in group.values() for op,_ in word})
    idx={x:i for i,x in enumerate(ops)}
    def items(w):
        return [f'item({idx[op]}u16,{str(term).lower()})' for op,term in w]
    lines=['pub mod measured_policies {','use super::*;',
           'use paired_policy::{self as law, Paths,Weights,represented,separates,total,variation,gap,witness};',
           'use application_prefix::{Word,TestCut}; use stopped_public_observer::{Item,Rule,cut};','verus! {',
           'pub struct Op{pub lane:u8,pub kind:u8,pub bytes:Seq<u8>,pub available:u32}',
           'pub open spec fn op(i:u16)->Op{match i {']
    for i,(lane,kind,data,count) in enumerate(ops):
        lines.append(f'{i} => Op{{lane:{lane},kind:{KINDS.index(kind)},bytes:{block([str(x)+"u8" for x in data])},available:{count}}},')
    lines+=['_=>Op{lane:255,kind:255,bytes:Seq::empty(),available:0}}}',
            'pub open spec fn item(i:u16,terminal:bool)->Item<Op>{Item{token:op(i),terminal}}']
    head=words['max'][CASES[0]][:16]
    lines.append('pub open spec fn prefix()->Word<Op>{'+block(items(head))+'}')
    for cpu,arm in ARMS:
        defs=[]
        for case,field in zip(CASES,FIELDS):
            word=words[cpu][case]
            name=arm+'_'+field
            lines+=['pub open spec fn '+name+'_head()->Word<Op>{'+block(items(word[:16]))+'}',
                    'pub open spec fn '+name+'_next()->Item<Op>{'+items(word[16:17])[0]+'}',
                    'pub open spec fn '+name+'_rest()->Word<Op>{'+block(items(word[17:]))+'}',
                    'pub open spec fn '+name+'()->Word<Op>{'+name+'_head().push('+name+'_next())+'+name+'_rest()}']
            defs.append(field+':'+name+'()')
        lines+=['pub open spec fn '+arm+'()->Paths<Op>{Paths{'+','.join(defs)+'}}']
    lines+=['proof fn shape(h:Word<Op>,e:Item<Op>,tail:Word<Op>)',
            'ensures ({let x=h.push(e)+tail; h.is_prefix_of(x) && x.len()>h.len() && x[h.len() as int]==e}),',
            '{assert((h.push(e)+tail).take(h.len() as int) =~= h);}',
            'pub proof fn measured() ensures represented(max_arm(),a53_arm()),separates(max_arm(),prefix()),prefix().len()==16, {']
    for field in FIELDS:
        name='max_arm_'+field
        lines.append(f'shape({name}_head(),{name}_next(),{name}_rest());')
    lines+=['}',
            'pub proof fn application<K>(l:Weights,r:Weights,s:K,rule:Rule<K,Op>,f:TestCut<Op>)',
            'requires total(l)>0,total(r)>0,',
            'ensures ({let a=max_arm();let b=a53_arm();let h=prefix();let v=if cut(s,rule,h).done(){0int}else{variation(l,r)};',
            '&&& -v<=gap(a,b,l,r,s,rule,f)<=v',
            '&&& gap(a,b,l,r,s,rule,witness(a,16,l,r))==v',
            '&&& {let q=law::overlap(l,r);let x=law::rows(a,q);let y=law::rows(b,q);let d=branching_root::longest(x)+1;',
            'let t=application_prefix::branching::allocation(x,1); prefix_application::cert(t,x,y,s,rule,d)',
            '&& prefix_application::lost(t,s,rule,total(q),d)==0 && total(q)+variation(l,r)==total(l)*total(r)}}),',
            '{ measured();law::tested(max_arm(),a53_arm(),prefix(),l,r,s,rule,f);',
            'law::attained(max_arm(),a53_arm(),prefix(),l,r,s,rule);',

            'law::overlap_certificate(max_arm(),a53_arm(),l,r,s,rule,f);}',
            'pub proof fn early_tag(f:TestCut<Op>) ensures ({let a=max_arm();let b=a53_arm();',
            'let l=Weights{header:5,receipt:3,eof:2};let r=Weights{header:2,receipt:8,eof:10};',
            'gap(a,b,l,r,(),law::first(),f)==0 && gap(law::tagged(a),law::tagged(b),l,r,(),law::first(),law::saw_header_policy())==80}),',
            '{measured();law::announcement(max_arm(),a53_arm(),prefix(),Weights{header:5,receipt:3,eof:2},Weights{header:2,receipt:8,eof:10},f);}',
            '}','}']
    return '\n'.join(lines)+'\n'
