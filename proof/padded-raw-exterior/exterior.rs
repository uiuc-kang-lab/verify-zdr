//! Weighted comparison from the stopped source observer to the adaptive packet driver.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,stream::Raw};
use crate::{machine as m,raw_experiment as x,raw_history as h};
verus! {
pub type Cut = (h::Full,bool);
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
pub struct Source<S:Raw,T,K,B,C>{
    pub runtime:x::Runtime<T,K,B,C>,pub initial:x::State<S,T,B>,pub ticks:Seq<x::Tick<S,K,C>>,
    // The actual exterior decision when the staged witness fails to describe this run.
    pub unresolved_vote:bool,
}
#[verifier::reject_recursive_types(P)]
pub struct Packet<P>{
    pub channels:Seq<m::Channel>,pub driver:m::Driver<P>,pub initial:m::State<P>,pub fuel:nat,
    pub cut:spec_fn(P)->Option<Cut>,
}
pub struct Ballot {pub exterior:bool,pub middle:bool,pub missing:bool,pub different:bool,pub vote_mismatch:bool}
pub open spec fn ballot<S:Raw,T,K,B,C,P>(s:Source<S,T,K,B,C>,p:Packet<P>)->Ballot{
    let end=m::run(p.channels,p.driver,p.initial,p.fuel);
    let middle=(p.driver.vote)(end);
    let packet_cut=(p.cut)(end);
    let reached=x::run(s.runtime,s.initial,s.ticks);
    let actual=match x::evaluate(s.runtime,s.initial,s.ticks){Some(v)=>v.0,None=>s.unresolved_vote};
    let source_cut=match reached {Some((state,stop))=>Some((state.history,stop)),None=>None};
    let missing=source_cut.is_none() || packet_cut.is_none();
    let different=!missing && source_cut!=packet_cut;
    Ballot{exterior:actual,middle,missing,different,vote_mismatch:!missing && !different && actual!=middle}
}
pub open spec fn loss(b:Ballot)->nat{(if b.missing{1nat}else{0})+(if b.different{1nat}else{0})+(if b.vote_mismatch{1nat}else{0})}
pub proof fn one<S:Raw,T,K,B,C,P>(s:Source<S,T,K,B,C>,p:Packet<P>)
    ensures ({
        let b=ballot(s,p);
        &&& loss(b)<=1 && (b.exterior!=b.middle ==> loss(b)==1)
        &&& x::evaluate(s.runtime,s.initial,s.ticks).is_none() ==> b.exterior==s.unresolved_vote && b.missing
    })
{}
pub open spec fn bit(b:bool)->nat{if b{1}else{0}}
pub open spec fn ext<U>(r:f::Law<U>,get:spec_fn(U)->Ballot)->nat{f::expectation(r,|u:U|bit(get(u).exterior))}
pub open spec fn mid<U>(r:f::Law<U>,get:spec_fn(U)->Ballot)->nat{f::expectation(r,|u:U|bit(get(u).middle))}
pub open spec fn cost<U>(r:f::Law<U>,get:spec_fn(U)->Ballot)->nat{f::expectation(r,|u:U|loss(get(u)))}
pub open spec fn applicable<U>(r:f::Law<U>,get:spec_fn(U)->Ballot)->bool{
    forall|j:int|0<=j<r.len() && (#[trigger] r[j]).1>0 ==> {
        let b=get(r[j].0);loss(b)<=1 && (b.exterior!=b.middle ==> loss(b)==1)}
}
proof fn arm<U>(r:f::Law<U>,get:spec_fn(U)->Ballot)
    requires applicable(r,get),
    ensures ext(r,get)<=mid(r,get)+cost(r,get),mid(r,get)<=ext(r,get)+cost(r,get),
        cost(r,get)<=f::weight(r), decreases r.len(),
{
    if r.len()>0{
        let pre=r.drop_last();let (u,w)=r.last();let b=get(u);
        assert forall|j:int|0<=j<pre.len() && (#[trigger] pre[j]).1>0 implies
            loss(get(pre[j].0))<=1 && (get(pre[j].0).exterior!=get(pre[j].0).middle ==> loss(get(pre[j].0))==1)
            by{assert(r[j]==pre[j]);}
        arm(pre,get);
        if w>0 {assert(r[r.len()-1]==(u,w));assert(loss(b)<=1 && (b.exterior!=b.middle ==> loss(b)==1));}
        assert(w*bit(b.exterior)<=w*bit(b.middle)+w*loss(b) && w*bit(b.middle)<=w*bit(b.exterior)+w*loss(b)
            && w*loss(b)<=w) by(nonlinear_arith) requires w==0 || (loss(b)<=1 && (b.exterior!=b.middle ==> loss(b)==1)),
            bit(b.exterior)<=1,bit(b.middle)<=1,b.exterior==b.middle ==> bit(b.exterior)==bit(b.middle);
    }
}
pub proof fn admissible<U,S:Raw,T,K,B,C,P>(rows:f::Law<U>,s:spec_fn(U)->Source<S,T,K,B,C>,p:spec_fn(U)->Packet<P>)
    ensures applicable(rows,|u:U|ballot(s(u),p(u))),
{
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let b=ballot(s(rows[j].0),p(rows[j].0));loss(b)<=1 && (b.exterior!=b.middle ==> loss(b)==1)
    } by{one(s(rows[j].0),p(rows[j].0));}
}
pub open spec fn distance(a:nat,b:nat)->nat{if a>b{(a-b) as nat}else{(b-a) as nat}}
pub proof fn compose<L,R>(left:f::Law<L>,right:f::Law<R>,l:spec_fn(L)->Ballot,r:spec_fn(R)->Ballot,d:nat,fee:nat)
    requires applicable(left,l),applicable(right,r),d>0,
        d*distance(mid(left,l)*f::weight(right),mid(right,r)*f::weight(left))<=fee,
    ensures ({
        let a=f::weight(left);let b=f::weight(right);
        d*distance(ext(left,l)*b,ext(right,r)*a)<=fee+d*(cost(left,l)*b+cost(right,r)*a)
    }),
{
    arm(left,l);arm(right,r);
    let a=f::weight(left);let b=f::weight(right);
    let e=ext(left,l);let v=mid(left,l);let w=mid(right,r);let f=ext(right,r);
    let x=cost(left,l);let y=cost(right,r);
    assert(distance(e*b,f*a)<=distance(v*b,w*a)+x*b+y*a) by(nonlinear_arith)
        requires e<=v+x,v<=e+x,f<=w+y,w<=f+y,
        distance(e*b,f*a)==(if e*b>f*a{(e*b-f*a)as nat}else{(f*a-e*b)as nat}),
        distance(v*b,w*a)==(if v*b>w*a{(v*b-w*a)as nat}else{(w*a-v*b)as nat});
    assert(d*distance(e*b,f*a)<=fee+d*(x*b+y*a)) by(nonlinear_arith)
        requires distance(e*b,f*a)<=distance(v*b,w*a)+x*b+y*a,d*distance(v*b,w*a)<=fee;
}
}
