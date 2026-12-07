//! Physical cuts from the caller continuation through its three cleanup loops.
//! The final observation reports the architectural *next* RIP and registers.
use crate::retired_epoch::{amount,authenticated as auth,client_rows,Capture,Registry};
use vstd::prelude::*;

verus! {

pub struct Sample {pub rip:u64,pub r13:u64,pub rax:u64}
pub enum Point {Setup(nat),Ids(nat,nat),Between(nat),Template(nat,nat),Call(nat),Input(nat),Returned}

pub open spec fn id_phase(pc:u64)->int {
    match pc {0xa79500=>0,0xa7950c=>1,0xa79518=>2,0xa79524=>3,0xa79528=>4,0xa7952f=>5,_=>-1}
}
pub open spec fn template_phase(pc:u64)->int {
    match pc {0xa79540=>0,0xa79545=>1,0xa7954a=>2,0xa7954f=>3,0xa79554=>4,0xa79558=>5,0xa7955e=>6,_=>-1}
}
// i=65 is the final RET. Store zero has a 3-byte encoding, subsequent stores four.
pub open spec fn input_pc(i:nat)->int {
    if i==0 {0xa7e190} else {0xa7e193+4*(i-1)}
}
pub open spec fn next_pc(s:Point,pc:u64)->bool {
    match s {
        Point::Setup(i)=>pc==if i==0 {0xa794f7u64} else {0xa794fbu64},
        Point::Ids(p,_)=>id_phase(pc)==p,
        Point::Between(i)=>pc==if i==0 {0xa79531u64} else {0xa79533u64},
        Point::Template(p,_)=>template_phase(pc)==p,
        Point::Call(i)=>pc==if i==0 {0xa79560u64} else {0xa79568u64},
        Point::Input(i)=>pc as int==input_pc(i),
        Point::Returned=>pc==0xa7956du64,
    }
}
pub open spec fn sample(s:Point,v:Sample)->bool {
    next_pc(s,v.rip) && match s {
        Point::Ids(_,r)=>r==v.r13 as nat,
        Point::Template(_,r)=>r==v.rax as nat,
        _=>true,
    }
}
pub open spec fn valid(s:Point)->bool {
    match s {
        Point::Setup(i)|Point::Between(i)|Point::Call(i)=>i<2,
        Point::Ids(p,r)=>p<6 && r%12==0 && if p<4 {r<1044} else {12<=r<=1044},
        Point::Template(p,r)=>p<7 && r%4==0 && if p<5 {r<136} else {4<=r<=136},
        Point::Input(i)=>i<=65,
        Point::Returned=>true,
    }
}
pub open spec fn advance(s:Point)->Point {
    match s {
        Point::Setup(i)=>if i==0 {Point::Setup(1)} else {Point::Ids(0,0)},
        Point::Ids(p,r)=>if p<3 {Point::Ids(p+1,r)} else if p==3 {Point::Ids(4,r+12)}
            else if p==4 {Point::Ids(5,r)} else if r==1044 {Point::Between(0)} else {Point::Ids(0,r)},
        Point::Between(i)=>if i==0 {Point::Between(1)} else {Point::Template(0,0)},
        Point::Template(p,r)=>if p<4 {Point::Template(p+1,r)} else if p==4 {Point::Template(5,r+4)}
            else if p==5 {Point::Template(6,r)} else if r==136 {Point::Call(0)} else {Point::Template(0,r)},
        Point::Call(i)=>if i==0 {Point::Call(1)} else {Point::Input(0)},
        Point::Input(i)=>if i<65 {Point::Input(i+1)} else {Point::Returned},
        Point::Returned=>Point::Returned,
    }
}
// One charge at each retired instruction, including ADD, CMP and JNE.
pub open spec fn ordinal(s:Point)->int {
    match s {
        Point::Setup(i)=>i as int,
        Point::Ids(p,r)=>2+6*((r/12) as int-if p>=4 {1int} else {0int})+p,
        Point::Between(i)=>524int+i,
        Point::Template(p,r)=>526+7*((r/4) as int-if p>=5 {1int} else {0int})+p,
        Point::Call(i)=>764int+i,
        Point::Input(i)=>766int+i,
        Point::Returned=>832,
    }
}
// This expression uses exactly the sampled architectural registers, independent
// of the raw-PC stream size. Valid samples always have a nonnegative ordinal.
pub open spec fn offset(v:Sample)->int {
    let a=id_phase(v.rip);let b=template_phase(v.rip);
    if a>=0 {2+6*((v.r13 as int)/12-if a>=4 {1int} else {0int})+a}
    else if b>=0 {526+7*((v.rax as int)/4-if b>=5 {1int} else {0int})+b}
    else {
        match v.rip {
            0xa794f7=>0,0xa794fb=>1,0xa79531=>524,0xa79533=>525,
            0xa79560=>764,0xa79568=>765,0xa7e190=>766,0xa7956d=>832,
            _=>767+(v.rip as int-0xa7e193)/4,
        }
    }
}

pub type Frontier=(int,int,int);
pub open spec fn frontier(s:Point)->Frontier {
    match s {
        Point::Setup(_)=>(0,0,0),
        Point::Ids(p,r)=>(r as int-if p>=4 {12int} else {0int}+4*(if p<3 {p} else {3}),0,0),
        Point::Between(_)=>(1044,0,0),
        Point::Template(p,r)=>(1044,r as int-if p>=5 {4int} else {0int}+if p<4 {p} else {4},0),
        Point::Call(_)=>(1044,136,0),
        Point::Input(i)=>(1044,136,i as int),
        Point::Returned=>(1044,136,65),
    }
}
pub open spec fn sampled_frontier(v:Sample)->Frontier {
    let a=id_phase(v.rip);let b=template_phase(v.rip);
    if a>=0 {(v.r13 as int-if a>=4 {12int} else {0int}+4*(if a<3 {a} else {3}),0,0)}
    else if b>=0 {(1044,v.rax as int-if b>=5 {4int} else {0int}+if b<4 {b} else {4},0)}
    else if v.rip==0xa794f7 || v.rip==0xa794fb {(0,0,0)}
    else if v.rip==0xa79531 || v.rip==0xa79533 {(1044,0,0)}
    else if 0xa7e190<=v.rip<=0xa7e293 {(1044,136,offset(v)-766)}
    else if v.rip==0xa7956d {(1044,136,65)}
    else {(1044,136,0)}
}
pub open spec fn writes(pc:u64)->Frontier {
    if 0<=id_phase(pc)<3 {(4,0,0)}
    else if 0<=template_phase(pc)<4 {(0,1,0)}
    else if 0xa7e190<=pc<0xa7e293 {(0,0,1)}
    else {(0,0,0)}
}
pub open spec fn sum(a:Frontier,b:Frontier)->Frontier {(a.0+b.0,a.1+b.1,a.2+b.2)}
pub open spec fn bytes(r:Seq<u64>)->Frontier decreases r.len() {
    if r.len()==0 {(0,0,0)} else {sum(writes(r.first()),bytes(r.skip(1)))}
}

proof fn phase_disjoint(pc:u64)
    ensures id_phase(pc)>=0 ==> template_phase(pc)<0 && pc<0xa7e190,
        template_phase(pc)>=0 ==> id_phase(pc)<0 && pc<0xa7e190,
{}
pub proof fn transition(s:Point,pc:u64)
    requires valid(s),!(s is Returned),next_pc(s,pc),
    ensures valid(advance(s)),ordinal(advance(s))==ordinal(s)+1,
        frontier(advance(s))==sum(frontier(s),writes(pc)),
{
    phase_disjoint(pc);
    match s {
        Point::Ids(p,r)=>{assert((r+12)/12==r/12+1);},
        Point::Template(p,r)=>{assert((r+4)/4==r/4+1);},
        _=>{},
    }
}
pub proof fn decoded(s:Point,v:Sample)
    requires valid(s),sample(s,v),
    ensures offset(v)==ordinal(s),sampled_frontier(v)==frontier(s),
{
    phase_disjoint(v.rip);
    match s {
        Point::Input(i)=>{if i>0 {assert((input_pc(i)-0xa7e193)/4==i-1);}},
        _=>{},
    }
}

// Check each retired address, then bind the resulting architectural state
// to the separately sampled next instruction. This permits cuts anywhere,
// including between the cursor increment and the branch reading its bound.
pub open spec fn checked(s:Point,r:Seq<u64>,last:Sample)->bool decreases r.len() {
    if r.len()==0 {sample(s,last)}
    else {!(s is Returned) && next_pc(s,r.first()) && checked(advance(s),r.skip(1),last)}
}
pub open spec fn end_state(s:Point,r:Seq<u64>)->Point decreases r.len() {
    if r.len()==0 {s} else {end_state(advance(s),r.skip(1))}
}
pub proof fn ledger(s:Point,r:Seq<u64>,last:Sample)
    requires valid(s),checked(s,r,last),
    ensures r.len()==offset(last)-ordinal(s),
        valid(end_state(s,r)),sample(end_state(s,r),last),
        frontier(end_state(s,r))==sum(frontier(s),bytes(r)),
    decreases r.len(),
{
    if r.len()==0 {decoded(s,last);}
    else {
        transition(s,r.first());
        ledger(advance(s),r.skip(1),last);
    }
}
pub proof fn physical(reg:Registry,v:Capture,s:Point,first:Sample,last:Sample)
    requires v.client.is_some(),reg(v.client.unwrap().thread) is Client,
        client_rows(reg,v.runs,v.client.unwrap().thread,v.client.unwrap().pcs),
        valid(s),sample(s,first),checked(s,auth::raw(reg,v),last),
    ensures amount(reg,v.runs,None)==offset(last)-offset(first)+auth::outside(reg,v.runs,v.client.unwrap().thread,None),
        sampled_frontier(last)==sum(sampled_frontier(first),bytes(auth::raw(reg,v))),
{
    decoded(s,first);
    ledger(s,auth::raw(reg,v),last);
    decoded(end_state(s,auth::raw(reg,v)),last);
    auth::split(reg,v.runs,v.client.unwrap().thread,v.client.unwrap().pcs);
}

// Irrelevant registers can differ (in particular RAX during the ID wipe).
pub open spec fn same_cut(a:Sample,b:Sample)->bool {
    &&& a.rip==b.rip
    &&& id_phase(a.rip)>=0 ==> a.r13==b.r13
    &&& template_phase(a.rip)>=0 ==> a.rax==b.rax
}
pub open spec fn capture(reg:Registry,v:Capture,s:Point,a:Sample,b:Sample)->bool {
    &&& v.client.is_some() && reg(v.client.unwrap().thread) is Client
    &&& client_rows(reg,v.runs,v.client.unwrap().thread,v.client.unwrap().pcs)
    &&& valid(s) && sample(s,a) && checked(s,auth::raw(reg,v),b)
}
pub proof fn paired(ra:Registry,a:Capture,x:Point,first:Sample,last:Sample,
    rb:Registry,b:Capture,y:Point,other_first:Sample,other_last:Sample)
    requires capture(ra,a,x,first,last),capture(rb,b,y,other_first,other_last),
        same_cut(first,other_first),same_cut(last,other_last),
    ensures amount(ra,a.runs,None)+auth::outside(rb,b.runs,b.client.unwrap().thread,None)
        ==amount(rb,b.runs,None)+auth::outside(ra,a.runs,a.client.unwrap().thread,None),
        bytes(auth::raw(ra,a))==bytes(auth::raw(rb,b)),
{
    physical(ra,a,x,first,last);physical(rb,b,y,other_first,other_last);
    assert(offset(first)==offset(other_first) && offset(last)==offset(other_last));
    assert(sampled_frontier(first)==sampled_frontier(other_first));
    assert(sampled_frontier(last)==sampled_frontier(other_last));
}

}
