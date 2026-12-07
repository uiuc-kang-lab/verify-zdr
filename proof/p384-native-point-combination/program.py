"""Generate the single-group schedule from exact native primitive calls and table indices."""


def require(ok,message):
    if not ok:
        raise ValueError(message)


def boolean(value):
    return str(value).lower()


def generate(record):
    groups={}
    slots={}
    for run in record['cases']:
        row,empty,neg,d=(run[k] for k in ('row','empty','negative','digit'))
        actions=run['actions']
        shapes={(): (False,False,False),('invert','add'):(True,False,True),
                ('add',):(False,False,True),('copy','blind'):(False,True,False)}
        require(tuple(actions) in shapes,'unrecognized physical operation order')
        shape=(*shapes[tuple(actions)],run['after_empty'],run['after_negative'])
        cls=0 if d is None or d==0 else (1 if d>0 else -1)
        groups.setdefault((row,empty,neg,cls),set()).add(shape)
        if cls:
            slots.setdefault(d,set()).add(run['slot'])
        else:
            require(run['slot']==-1,'empty digit looked up a point')
    require(len(record['cases'])==144 and len(groups)==24 and len(slots)==16,
            'missing native digit partitions')
    require(all(len(x)==1 for x in groups.values()) and all(len(x)==1 for x in slots.values()),
            'one control class has unequal effects')
    def expr(row,empty,neg,sgn):
        value,=groups[row,empty,neg,sgn]
        fields=','.join(f'{k}:{boolean(v)}' for k,v in zip(('flip','load','add','empty','negative'),value))
        return 'Plan{'+fields+', slot:slot(d)}'
    def branch(condition,yes,no):
        return yes if yes==no else f'if {condition} {{ {yes} }} else {{ {no} }}'
    def sign(row,empty,neg):
        return branch('d==0',expr(row,empty,neg,0),
                      branch('d<0',expr(row,empty,neg,-1),expr(row,empty,neg,1)))
    def empty_case(row,empty):
        return branch('negative',sign(row,empty,True),sign(row,empty,False))
    def row_case(row):
        return branch('empty',empty_case(row,True),empty_case(row,False))
    selector=branch('row==0',row_case(0),row_case(1))
    slot='0nat'
    for d,v in sorted(slots.items(),reverse=True):
        n,=v
        slot=branch(f'd=={d}',str(n)+'nat',slot)
    def trace_expression(base,i):
        v=base
        for _ in range(i):
            v=['add',v,['double',base]]
        return v
    for key,trial in record['preparation'].items():
        widths=map(int,key.split(','))
        for name,vals,w in zip(('Q','G'),trial['expressions'],widths,strict=True):
            require(vals==[trace_expression(name,i) for i in range(1<<(w-1))],
                    'table constructor does not follow copy, double, previous-plus-double')
    require(record['columns']==[[['EC_POINT_dbl','0x3c98d0']],[]] and
            record['final']==[[],[['EC_POINT_invert','0x3c9ac4']],
                              [['EC_POINT_set_to_infinity','0x3c9aa0']],[['EC_POINT_set_to_infinity','0x3c9aa0']]],
            'different group operations at the column or final handoff')
    head='''use vstd::prelude::*;
use crate::combination::Group;
verus! {
pub struct Plan {pub flip:bool,pub load:bool,pub add:bool,pub empty:bool,pub negative:bool,pub slot:nat}
pub open spec fn build<T>(o:Group<T>,base:T,previous:T)->T { (o.add)(previous,(o.add)(base,base)) }
pub open spec fn double_column(empty:bool)->bool { !empty }
pub open spec fn finish(empty:bool,negative:bool)->nat { if empty {2} else if negative {1} else {0} }
'''
    body=f'pub open spec fn slot(d:int)->nat {{ {slot} }}\n'
    body+=f'pub open spec fn plan(row:nat,empty:bool,negative:bool,d:int)->Plan {{ {selector} }}\n'
    law='''pub proof fn classify(row:nat,empty:bool,neg:bool,d:int)
    requires row<2,-16<d<16,d==0 || d%2==1
    ensures ({
        let p=plan(row,empty,neg,d);
        &&& p.empty==(empty && d==0)
        &&& p.negative==(if d==0 {neg} else {d<0})
        &&& p.flip==(d!=0 && !empty && neg!=(d<0))
        &&& p.load==(d!=0 && empty)
        &&& p.add==(d!=0 && !empty)
        &&& (d!=0 ==> 2*p.slot+1 == (if d<0 {-d} else {d}))
    })
{}
}
'''
    return head+body+law
