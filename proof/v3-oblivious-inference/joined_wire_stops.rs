//! Project byte landmarks and service events from the same completed session.
//! k counts causal events, and index(k) is the number of service slots consumed.
//! Idle periods allow equal index values at distinct causal events.
use super::{joined::credit::{self,cut::{Event,Phase,State}},stopped,sweeps};
use crate::receipt_time_profile::signed;
use vstd::prelude::*;
verus! {
pub struct Session {
    pub action:signed::Events,pub index:spec_fn(nat)->nat,
    pub states:Seq<State>,pub events:Seq<Event>,pub points:Seq<credit::Point>,
    pub queues:Seq<credit::Queue>,pub flags:Seq<u32>,
    pub lower:nat,pub last_byte:nat,pub first_byte:nat,pub upper:nat,
}
pub open spec fn linked(s:Session)->bool {
    let e=s.action;let ix=s.index;let sign=ix(e.issued);
    &&& signed::accepted(e) && signed::nondecreasing(ix)
    &&& s.lower<s.last_byte<=e.request_open && e.issued<=s.first_byte<s.upper
    &&& ix(s.upper)<=s.events.len() && 0<sign<=s.events.len()
    &&& s.events[sign as int-1]==Event::Sign
    &&& forall|i:int| 0<=i<s.events.len() && #[trigger] s.events[i]==Event::AuthenticatedJob
            ==> ix(e.request_open)<=i
    &&& credit::observed(s.states,s.events,s.points) && credit::queues(s.events,s.queues,s.flags)
    &&& s.states[0].phase==Phase::Before && s.states[0].model==0 && s.points[0]==credit::begin()
}
pub open spec fn matches_stop(s:Session,k:nat,o:stopped::Observation)->bool {
    let n=(s.index)(k);
    &&& stopped::faithful(o) && n<=s.events.len()
    &&& o.events==s.events.take(n as int)
    &&& o.states==s.states.take(n as int+1) && o.points==s.points.take(n as int+1)
}
pub proof fn marker(s:Session,k:nat,o:stopped::Observation)
    requires linked(s),matches_stop(s,k,o),
    ensures
        k<=s.lower ==> stopped::generator(o)==0,
        k>=s.first_byte ==> stopped::generator(o)==2_015_148_178_841,
        stopped::generator(o)<=2_015_148_178_841,
        ({let guest=stopped::generator(o)+stopped::other_guests(o);let b=sweeps::host_bounds(o.capture);
          guest+b.low<=sweeps::total(o.capture).unwrap()<=guest+b.high}),
{
    stopped::at_stop(o);
    let e=s.action;let ix=s.index;let n=ix(k);let sign=ix(e.issued);
    signed::byte_cuts(e,ix,s.lower,s.last_byte,s.first_byte,s.upper);
    signed::at_cut(e,k);
    let i=sign as int-1;
    assert(credit::observed(s.states,s.events,s.points));
    assert(0<=i<s.events.len());
    assert(credit::cut::step(s.states[i],s.events[i],s.states[i+1]));
    assert(s.states[sign as int].phase==Phase::Signed);
    assert(o.states.last()==s.states[n as int]);
    let early=if k<=s.lower {n} else {0nat};
    let late=if k>=s.first_byte {n} else {sign};
    assert forall|i:int| 0<=i<early implies #[trigger] s.events[i]!=Event::AuthenticatedJob by {}
    credit::frontiers(s.states,s.events,s.points,s.queues,s.flags,early,sign,late);
}
// At matching endpoint classes the full fixed contribution cancels. Interior
// stops can lie in different native calls and retain the signed ordinal delta.
pub proof fn difference(a:Session,k:nat,x:stopped::Observation,b:Session,j:nat,y:stopped::Observation)
    requires linked(a),linked(b),matches_stop(a,k,x),matches_stop(b,j,y),
    ensures ({
        let hx=sweeps::host_bounds(x.capture);let hy=sweeps::host_bounds(y.capture);
        let delta=stopped::generator(y) as int-stopped::generator(x) as int;
        let rem=stopped::other_guests(y) as int-stopped::other_guests(x) as int;
        let total=sweeps::total(y.capture).unwrap() as int-sweeps::total(x.capture).unwrap() as int;
        &&& ((k<=a.lower && j<=b.lower) || (k>=a.first_byte && j>=b.first_byte)) ==> delta==0
        &&& delta+rem+hy.low as int-hx.high as int<=total<=delta+rem+hy.high as int-hx.low as int
        &&& total==0 ==> hx.low as int-hy.high as int-delta<=rem<=hx.high as int-hy.low as int-delta
    }),
{marker(a,k,x);marker(b,j,y);stopped::difference(x,y);}
}
