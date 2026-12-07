//! Residual cost of a bounded observer reading one chronological event per probe.
use vstd::prelude::*;
use roster::{noise,support,traffic,two,workers as w};
use crate::{device_rows as dev,exposure as x,history_laws as law,hybrid as h,
    normalized,overlap as z,prices,timed_issuer as t};
use crate::history_laws::{delta, refine, surplus, votes, Laws};

verus! {

#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(Q)]
pub struct Observer<E,Q> {
    pub choose: spec_fn(Seq<bool>) -> Option<Q>,
    pub answer: spec_fn(Q,E) -> bool,
    pub vote: spec_fn(Seq<bool>) -> bool,
}

pub open spec fn accepts<T,E,Q>(observer: Observer<E,Q>, event: spec_fn(T,nat)->E,
    history: T, prefix: Seq<bool>, remaining: nat) -> bool
    decreases remaining,
{
    match (observer.choose)(prefix) {
        Some(query) if remaining > 0 => {
            let bit = (observer.answer)(query,event(history,prefix.len()));
            accepts(observer,event,history,prefix.push(bit),(remaining-1) as nat)
        },
        _ => (observer.vote)(prefix),
    }
}

// A finite chronological trace has a public end symbol on every later probe.
pub open spec fn at<E>(trace: Seq<E>, index: nat) -> Option<E> {
    if index < trace.len() { Some(trace[index as int]) } else { None }
}

// Changing any event after the probe budget cannot change the host vote.
pub proof fn causal<E,Q>(observer: Observer<Option<E>,Q>, left: Seq<E>, right: Seq<E>,
    prefix: Seq<bool>, remaining: nat)
    requires forall|i:nat| prefix.len() <= i < prefix.len()+remaining ==>
        #[trigger] at(left,i) == at(right,i),
    ensures accepts(observer,|s:Seq<E>,i:nat| at(s,i),left,prefix,remaining)
        == accepts(observer,|s:Seq<E>,i:nat| at(s,i),right,prefix,remaining),
    decreases remaining,
{
    if let Some(query) = (observer.choose)(prefix) {
        if remaining > 0 {
            assert(at(left,prefix.len()) == at(right,prefix.len()));
            let bit = (observer.answer)(query,at(left,prefix.len()));
            causal(observer,left,right,prefix.push(bit),(remaining-1) as nat);
        }
    }
}

pub open spec fn charge<T,E,Q>(vs: Seq<T>, laws: Laws<T>, selected: spec_fn(T)->bool,
    observer: Observer<E,Q>, event: spec_fn(T,nat)->E, prefix: Seq<bool>, remaining: nat) -> nat
    decreases remaining,
{
    match (observer.choose)(prefix) {
        Some(query) if remaining > 0 => {
            let bit = |v:T| (observer.answer)(query,event(v,prefix.len()));
            let yes = |v:T| selected(v) && bit(v);
            let no = |v:T| selected(v) && !bit(v);
            let a = delta(vs,laws,yes);
            let b = delta(vs,laws,no);
            let up = surplus(a)+surplus(b);
            let down = surplus(-a)+surplus(-b);
            (if up<down { up } else { down })
                + charge(vs,laws,yes,observer,event,prefix.push(true),(remaining-1) as nat)
                + charge(vs,laws,no,observer,event,prefix.push(false),(remaining-1) as nat)
        },
        _ => 0,
    }
}

pub proof fn bounded_vote<T,E,Q>(vs: Seq<T>, laws: Laws<T>, selected: spec_fn(T)->bool,
    observer: Observer<E,Q>, event: spec_fn(T,nat)->E, prefix: Seq<bool>, remaining: nat)
    ensures ({
        let mass = delta(vs,laws,selected);
        let cost = charge(vs,laws,selected,observer,event,prefix,remaining);
        let accepted = |v:T| selected(v) && accepts(observer,event,v,prefix,remaining);
        -surplus(-mass)-cost <= delta(vs,laws,accepted) <= surplus(mass)+cost
    }),
    decreases remaining,
{
    let accepted = |v:T| selected(v) && accepts(observer,event,v,prefix,remaining);
    match (observer.choose)(prefix) {
        Some(query) if remaining > 0 => {
            let bit = |v:T| (observer.answer)(query,event(v,prefix.len()));
            let yes = |v:T| selected(v) && bit(v);
            let no = |v:T| selected(v) && !bit(v);
            let left = prefix.push(true);
            let right = prefix.push(false);
            let rest = (remaining-1) as nat;
            bounded_vote(vs,laws,yes,observer,event,left,rest);
            bounded_vote(vs,laws,no,observer,event,right,rest);
            refine(vs,laws,selected,bit);
            refine(vs,laws,accepted,bit);
            assert((|v:T| accepted(v) && bit(v)) =~=
                (|v:T| yes(v) && accepts(observer,event,v,left,rest)));
            assert((|v:T| accepted(v) && !bit(v)) =~=
                (|v:T| no(v) && accepts(observer,event,v,right,rest)));
        },
        _ => {
            if (observer.vote)(prefix) {
                assert(accepted =~= selected);
            } else {
                assert(accepted =~= (|_:T| false));
                let never = |_:T| false;
                refine(vs,laws,never,never);
                assert((|v:T| never(v) && never(v)) =~= never);
                assert((|v:T| never(v) && !never(v)) =~= never);
            }
        },
    }
}

// Supplies the signed cost premise of history_laws::release_with_residual.
pub proof fn release_cost<T,E,Q>(vs: Seq<T>, laws: Laws<T>, observer: Observer<E,Q>,
    event: spec_fn(T,nat)->E, remaining: nat)
    requires ({
        let all = |_:T| true;
        &&& votes(vs,laws.real,all) == votes(vs,laws.ideal,all)
        &&& votes(vs,laws.model_real,all) == votes(vs,laws.model_ideal,all)
    }),
    ensures ({
        let cost = charge(vs,laws,|_:T| true,observer,event,seq![],remaining);
        let vote = |v:T| accepts(observer,event,v,seq![],remaining);
        -cost <= delta(vs,laws,vote) <= cost
    }),
{
    let all = |_:T| true;
    bounded_vote(vs,laws,all,observer,event,seq![],remaining);
    assert((|v:T| all(v) && accepts(observer,event,v,seq![],remaining)) =~=
        (|v:T| accepts(observer,event,v,seq![],remaining)));
}

// Deployments and reference populations must describe this same schedule and event projection.
pub proof fn application<P:noise::Primitives,A,S,T,E,Q>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:x::Projection<S,T>,
    observer:Observer<E,Q>,event:spec_fn(T,nat)->E,remaining:nat,
    vs:Seq<T>,laws:Laws<T>,mass:nat)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==accepts(observer,event,#[trigger] proj(v,j),seq![],remaining),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        mass>0,
        votes(vs,laws.real,|_:T|true)==mass,votes(vs,laws.ideal,|_:T|true)==mass,
        votes(vs,laws.model_real,|_:T|true)==mass,votes(vs,laws.model_ideal,|_:T|true)==mass,
        ({
            let world=law::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
            &&& j>0
            &&& x::marginal(s,world,true,law::bins(vs,laws.model_real),j,mass)
            &&& x::marginal(s,world,false,law::bins(vs,laws.model_ideal),j,mass)
        }),
    ensures ({
        let world=law::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
        let cost=charge(vs,laws,|_:T|true,observer,event,seq![],remaining);
        let f=|v:T| accepts(observer,event,v,seq![],remaining);
        let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*j*traffic::dist(votes(vs,laws.real,f),votes(vs,laws.ideal,f))<=
            d*j*cost+mass*(d*risk+price)
    }),
{
    let f=|v:T| accepts(observer,event,v,seq![],remaining);
    let cost=charge(vs,laws,|_:T|true,observer,event,seq![],remaining);
    release_cost(vs,laws,observer,event,remaining);
    law::release_with_residual::<P,_,_,_>(s,a,p,l,r,start,n,d,caps,proj,f,vs,laws,mass,cost);
}

}
