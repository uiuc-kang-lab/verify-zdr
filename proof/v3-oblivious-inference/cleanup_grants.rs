//! Adaptive grants during private erasure, counted on one enrolled client task.
use crate::retired_epoch::{amount, authenticated as auth, first_read::cleanup as wipe,
    Capture, Registry, Task};
use vstd::prelude::*;

verus! {

// A memory row has one entry per architectural data access by this instruction.
// Each entry gives write/read, byte address relative to the caller frame, and width.
pub type Access=(bool,int,int);
pub type Footprint=Seq<Seq<Access>>;

pub open spec fn access(n:int,begin:int,end:int,period:int,active:int,width:int,stride:int,
    base:int,write:bool)->Seq<Access> {
    if begin<=n<end && period>0 && (n-begin)%period<active {
        seq![(write,base+stride*((n-begin)/period)+width*((n-begin)%period),width)]
    } else {Seq::empty()}
}
// The native checker expands these descriptors against every retired instruction.
pub open spec fn row(n:int)->Seq<Access> {
    access(n,0,1,1,1,1,1,15,true)
    +access(n,2,524,6,3,4,12,312,true)
    +access(n,526,764,7,4,1,4,48,true)
    +access(n,765,766,1,1,8,0,-8,true)
    +access(n,766,831,1,1,1,1,188,true)
    +access(n,831,832,1,1,8,0,-8,false)
}
pub open spec fn footprint(begin:int,n:nat)->Footprint {
    Seq::new(n,|i:int|row(begin+i))
}

pub struct Cut {pub capture:Capture, pub first:wipe::Sample, pub last:wipe::Sample,
    pub client_memory:Footprint}
// All included retirement since the previous observation, the next client RIP,
// and the number of bytes overwritten in each of the three scratch regions.
pub type Observation=(nat,u64,wipe::Frontier,Footprint);
pub type History=Seq<Observation>;
pub type Policy=spec_fn(History)->Option<nat>;
pub type OtherWork=spec_fn(History)->nat;

pub open spec fn observed(reg:Registry,c:Cut)->Observation {
    (amount(reg,c.capture.runs,None),c.last.rip,wipe::sampled_frontier(c.last),c.client_memory)
}
pub open spec fn charge(s:wipe::Point,q:nat)->nat {
    let remaining=(832-wipe::ordinal(s)) as nat;
    if q<remaining {q} else {remaining}
}

proof fn unique_pc(s:wipe::Point,a:u64,b:u64)
    requires wipe::valid(s),wipe::next_pc(s,a),wipe::next_pc(s,b),
    ensures a==b,
{
    match s {
        wipe::Point::Ids(_,_)=>{},
        wipe::Point::Template(_,_)=>{},
        _=>{},
    }
}

// Both traces start at the same semantic state. The only cross-trace premise
// about progress is how many client instructions retired in this grant.
pub proof fn same_grant(s:wipe::Point,a:Seq<u64>,b:Seq<u64>,x:wipe::Sample,y:wipe::Sample)
    requires wipe::valid(s),a.len()==b.len(),wipe::checked(s,a,x),wipe::checked(s,b,y),
    ensures a==b,wipe::end_state(s,a)==wipe::end_state(s,b),
        x.rip==y.rip,wipe::same_cut(x,y),wipe::sampled_frontier(x)==wipe::sampled_frontier(y),
    decreases a.len(),
{
    if a.len()==0 {
        assert(a =~= b);
        unique_pc(s,x.rip,y.rip);
        wipe::decoded(s,x);wipe::decoded(s,y);
        match s {
            wipe::Point::Ids(_,_)=>{},wipe::Point::Template(_,_)=>{},_=>{},
        }
    } else {
        unique_pc(s,a.first(),b.first());
        wipe::transition(s,a.first());
        same_grant(wipe::advance(s),a.skip(1),b.skip(1),x,y);
        assert(a =~= seq![a.first()]+a.skip(1));
        assert(b =~= seq![b.first()]+b.skip(1));
    }
}

pub open spec fn history(reg:Registry,h:History,cuts:Seq<Cut>)->History decreases cuts.len() {
    if cuts.len()==0 {h} else {history(reg,h.push(observed(reg,cuts.first())),cuts.skip(1))}
}

pub open spec fn accepts(reg:Registry,t:Task,s:wipe::Point,policy:Policy,other:OtherWork,
    h:History,cuts:Seq<Cut>,fuel:nat)->bool decreases fuel {
    if fuel==0 || policy(h).is_none() {cuts.len()==0}
    else if cuts.len()==0 {false}
    else {
        let c=cuts.first();let raw=auth::raw(reg,c.capture);
        &&& c.capture.client.unwrap().thread==t
        &&& wipe::capture(reg,c.capture,s,c.first,c.last)
        &&& c.client_memory==footprint(wipe::ordinal(s),raw.len())
        &&& raw.len()==charge(s,policy(h).unwrap())
        &&& auth::outside(reg,c.capture.runs,t,None)==other(h)
        &&& accepts(reg,t,wipe::end_state(s,raw),policy,other,h.push(observed(reg,c)),cuts.skip(1),(fuel-1) as nat)
    }
}

// A host may choose the next grant or stop using all previous observations.
// Other enrolled tasks may execute in any order within the public outside fee.
pub proof fn adaptive(ra:Registry,ta:Task,a:Seq<Cut>,rb:Registry,tb:Task,b:Seq<Cut>,
    s:wipe::Point,policy:Policy,other:OtherWork,h:History,fuel:nat)
    requires accepts(ra,ta,s,policy,other,h,a,fuel),accepts(rb,tb,s,policy,other,h,b,fuel),
    ensures history(ra,h,a)==history(rb,h,b),
    decreases fuel,
{
    if fuel>0 && policy(h).is_some() {
        let x=a.first();let y=b.first();
        let ax=auth::raw(ra,x.capture);let by=auth::raw(rb,y.capture);
        same_grant(s,ax,by,x.last,y.last);
        auth::split(ra,x.capture.runs,ta,x.capture.client.unwrap().pcs);
        auth::split(rb,y.capture.runs,tb,y.capture.client.unwrap().pcs);
        assert(observed(ra,x)==observed(rb,y));
        adaptive(ra,ta,a.skip(1),rb,tb,b.skip(1),wipe::end_state(s,ax),policy,other,
            h.push(observed(ra,x)),(fuel-1) as nat);
    }
}

pub open spec fn advance_by(s:wipe::Point,n:nat)->wipe::Point decreases n {
    if n==0 {s} else {advance_by(wipe::advance(s),(n-1) as nat)}
}
proof fn advances(s:wipe::Point,r:Seq<u64>)
    ensures wipe::end_state(s,r)==advance_by(s,r.len()),
    decreases r.len(),
{
    if r.len()>0 {advances(wipe::advance(s),r.skip(1));}
}
pub open spec fn public_pc(s:wipe::Point)->u64 {
    choose|p:u64| wipe::next_pc(s,p)
}

// The simulator takes no private input, register sample, trace, or actual count.
pub open spec fn simulate(s:wipe::Point,policy:Policy,other:OtherWork,h:History,fuel:nat)->History
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() {h} else {
        let n=charge(s,policy(h).unwrap());
        let e=advance_by(s,n);
        simulate(e,policy,other,h.push((n+other(h),public_pc(e),wipe::frontier(e),footprint(wipe::ordinal(s),n))),(fuel-1) as nat)
    }
}

pub proof fn refines(reg:Registry,t:Task,s:wipe::Point,policy:Policy,other:OtherWork,h:History,
    cuts:Seq<Cut>,fuel:nat)
    requires accepts(reg,t,s,policy,other,h,cuts,fuel),
    ensures history(reg,h,cuts)==simulate(s,policy,other,h,fuel),
    decreases fuel,
{
    if fuel>0 && policy(h).is_some() {
        let c=cuts.first();
        let r=auth::raw(reg,c.capture);
        let end=wipe::end_state(s,r);
        advances(s,r);
        wipe::ledger(s,r,c.last);
        wipe::decoded(end,c.last);
        assert(exists|p:u64| wipe::next_pc(end,p)) by {assert(wipe::next_pc(end,c.last.rip));}
        unique_pc(end,public_pc(end),c.last.rip);
        auth::split(reg,c.capture.runs,t,c.capture.client.unwrap().pcs);
        assert(observed(reg,c)==(r.len()+other(h),public_pc(end),wipe::frontier(end),footprint(wipe::ordinal(s),r.len())));
        refines(reg,t,end,policy,other,h.push(observed(reg,c)),cuts.skip(1),(fuel-1) as nat);
    }
}

}
