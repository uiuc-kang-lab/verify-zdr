//! Integer timing fits and tests of a public milestone on stopped runs.
use crate::{history_distance as hd,distance as d};
use vstd::prelude::*;

verus! {
pub open spec fn center(lo:nat,hi:nat)->nat {(lo+hi)/2}
pub open spec fn radius(lo:nat,hi:nat)->nat {(hi-center(lo,hi)) as nat}
pub open spec fn fits(time:nat,at:nat,r:nat)->bool {
    time<=at+r && at<=time+r
}

// This covers recorded timestamps, including odd ranges on a 1 ns grid.
pub proof fn minimax(lo:nat,hi:nat,t:nat,other:nat,r:nat)
    requires lo<=t<=hi,
    ensures fits(t,center(lo,hi),radius(lo,hi)),
        fits(lo,other,r) && fits(hi,other,r) ==> radius(lo,hi)<=r,
{}
pub proof fn ordered(l1:nat,h1:nat,l2:nat,h2:nat)
    requires l1<=l2,h1<=h2,
    ensures center(l1,h1)<=center(l2,h2),
{}

pub open spec fn uniform(bounds:Seq<(nat,nat)>)->nat decreases bounds.len() {
    if bounds.len()==0 {0} else {
        let last=bounds.last(); let r=radius(last.0,last.1); let prior=uniform(bounds.drop_last());
        if r>prior {r} else {prior}
    }
}

pub open spec fn covers(bounds:Seq<(nat,nat)>,plan:Seq<nat>,r:nat)->bool {
    plan.len()==bounds.len() && forall|i:int| 0<=i<bounds.len() ==> ({
        let (lo,hi)=(#[trigger] bounds[i]);
        fits(lo,plan[i],r) && fits(hi,plan[i],r)
    })
}

// The coordinatewise integer centers attain the smallest uniform radius
// even compared with plans that need not be chronologically ordered.
pub proof fn profile(bounds:Seq<(nat,nat)>,other:Seq<nat>,r:nat)
    requires forall|i:int| 0<=i<bounds.len() ==> (#[trigger] bounds[i]).0<=bounds[i].1,
    ensures ({
        let plan=bounds.map(|_:int,b:(nat,nat)| center(b.0,b.1));
        &&& covers(bounds,plan,uniform(bounds))
        &&& covers(bounds,other,r) ==> uniform(bounds)<=r
    }),
    decreases bounds.len(),
{
    if bounds.len()>0 {
        let k=bounds.len()-1; let b=bounds[k]; let prior=bounds.drop_last();
        let p=prior.map(|_:int,b:(nat,nat)| center(b.0,b.1));
        let plan=bounds.map(|_:int,b:(nat,nat)| center(b.0,b.1));
        assert forall|i:int| 0<=i<prior.len() implies (#[trigger] prior[i]).0<=prior[i].1 by {
            assert(prior[i]==bounds[i]);
        }
        let tail=if other.len()==bounds.len() {other.take(k)} else {Seq::empty()};
        if covers(bounds,other,r) {
            assert forall|i:int| 0<=i<prior.len() implies ({
                let (lo,hi)=(#[trigger] prior[i]); fits(lo,tail[i],r) && fits(hi,tail[i],r)
            }) by {assert(prior[i]==bounds[i] && tail[i]==other[i]);}
            minimax(b.0,b.1,b.1,other[k],r);
        }
        profile(prior,tail,r);
        minimax(b.0,b.1,b.0,0,0);minimax(b.0,b.1,b.1,0,0);
        assert forall|i:int| 0<=i<bounds.len() implies ({
            let (lo,hi)=(#[trigger] bounds[i]);fits(lo,plan[i],uniform(bounds)) && fits(hi,plan[i],uniform(bounds))
        }) by {
            if i<k {assert(prior[i]==bounds[i] && p[i]==plan[i]);}
        }
    }
}

pub open spec fn release(ready:nat,target:nat)->nat {if ready>target {ready} else {target}}
pub open spec fn needed(ready:nat,time:nat,first:nat)->nat {
    let wait=(time-ready) as nat;let half=radius(first,time);
    if wait<half {wait} else {half}
}

// 'first' is the earliest observed forwarding completion for this phase.
// The latest shared target consistent with that row is first+r. A late
// complete receive enforces its own lower bound on the forwarding time.
pub proof fn causal_fit(first:nat,first_ready:nat,ready:nat,time:nat,r:nat,other:nat)
    requires first_ready<=first<=time,ready<=time,
    ensures needed(ready,time,first)<=r ==> fits(time,release(ready,first+r),r),
        fits(first,release(first_ready,other),r) && fits(time,release(ready,other),r)
            ==> needed(ready,time,first)<=r,
{}

// If the ideal arm has its own receive time, its discrepancy adds at most
// the receive-time error to the fitted release error, before dispatch costs.
pub proof fn independent_receive(actual:nat,ready:nat,ideal_ready:nat,target:nat,fit:nat,arrival:nat)
    requires fits(actual,release(ready,target),fit),fits(ready,ideal_ready,arrival),
    ensures fits(actual,release(ideal_ready,target),fit+arrival),
{}

// Three independently sampled laws may have unrelated total weights.
// 'event' is applied to every stopped view. An absent milestone may be
// part of the view, so no run is silently conditioned on completion.
pub open spec fn rate<S,C,V>(rows:hd::Runs<S,C>,out:hd::Output<S,C,V>,event:d::Test<V>)->real {
    hd::accepted(rows,out,event) as real / hd::total(rows) as real
}
pub open spec fn abs(x:real)->real {if x<0real {-x} else {x}}

// The same public simulator must give the event one acceptance probability
// for setups that the interface cannot distinguish. At least one original
// setup pays half the separation for this test, whatever that probability is.
pub proof fn shared_simulator<S,C,R,T,I,K,V>(a:hd::Runs<S,C>,b:hd::Runs<R,T>,s:hd::Runs<I,K>,
    left:hd::Output<S,C,V>,right:hd::Output<R,T,V>,sim:hd::Output<I,K,V>,event:d::Test<V>)
    requires hd::total(a)>0,hd::total(b)>0,hd::total(s)>0,
    ensures ({
        let x=rate(a,left,event);let y=rate(b,right,event);let z=rate(s,sim,event);
        &&& abs(x-y)/2real<=abs(x-z) || abs(x-y)/2real<=abs(y-z)
        &&& abs(x-(x+y)/2real)==abs(x-y)/2real && abs(y-(x+y)/2real)==abs(x-y)/2real
    }),
{}
}
