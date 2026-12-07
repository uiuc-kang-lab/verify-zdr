//! Enclose the full-observation vote difference on the two original trial populations.
use super::{compact_game, horizon, online_lookup as comparison, sampler, source_lookup as source};
use crate::{original_game::{self as game, causal_coin_tree, finite_oracle::{expectation,weight,Law},
    recorded_trial as typed, trial_sampling as sampling},recorded_world as records};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub ghost struct Counts { pub yes:nat, pub unknown:nat }
impl Counts {
    pub open spec fn upper(self)->nat {self.yes+self.unknown}
}

pub open spec fn signed_low(source:Counts,comparison:Counts)->int {
    source.yes as int - comparison.upper() as int
}
pub open spec fn signed_high(source:Counts,comparison:Counts)->int {
    source.upper() as int - comparison.yes as int
}
pub open spec fn magnitude(x:int)->nat {if x<0 {(-x) as nat}else{x as nat}}

pub open spec fn lower_abs(left:Counts,right:Counts)->nat {
    let lo=signed_low(left,right);let hi=signed_high(left,right);
    if lo>0 {lo as nat}else if hi<0 {(-hi) as nat}else{0nat}
}
pub open spec fn upper_abs(left:Counts,right:Counts)->nat {
    let lo=magnitude(signed_low(left,right));let hi=magnitude(signed_high(left,right));
    if lo>hi{lo}else{hi}
}

pub proof fn bounds(a:nat,b:nat,left:Counts,right:Counts,w:nat)
    requires left.yes<=a<=left.upper()<=w,right.yes<=b<=right.upper()<=w,
    ensures ({
        let delta=a as int-b as int;
        &&& signed_low(left,right)<=delta<=signed_high(left,right)
        &&& lower_abs(left,right)<=magnitude(delta)<=upper_abs(left,right)<=w
        &&& (lower_abs(left,right)>0)==(left.yes>right.upper() || right.yes>left.upper())
        &&& left.unknown==0 && right.unknown==0 ==>
            (signed_low(left,right)==delta && signed_high(left,right)==delta && lower_abs(left,right)==upper_abs(left,right))
    }),
{}

proof fn vote_mass<X>(rows:Law<X>,vote:spec_fn(X)->Option<nat>)
    requires forall|x:X| (#[trigger] vote(x)).unwrap_or(0)<=1,
    ensures expectation(rows,|x:X|vote(x).unwrap_or(0))
        +expectation(rows,|x:X|if vote(x).is_none(){1nat}else{0nat})<=weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        vote_mass(rows.drop_last(),vote);
        let (x,m)=rows.last();let a=vote(x).unwrap_or(0);let u=if vote(x).is_none(){1nat}else{0nat};
        assert(a+u<=1);
        assert(m*a+m*u<=m) by(nonlinear_arith) requires a+u<=1;
    }
}

proof fn population_mass<Z,S,P,U,A>(initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat)
    ensures weight(sampling::trials(sampler(initial),obs,horizon(d),setup))==
        weight(setup)*weight(causal_coin_tree::fair(16*d)),
{
    let h=horizon(d);let p=sampler(initial);
    let f=|x:(Z,Seq<bool>)|sampling::sample(p,obs,h,x.0,x.1);
    game::weighted_push(sampling::tickets(setup,h.bits()),f,|_|1nat);
    sampling::ticket_weight(setup,h.bits());
}

/// Positive and unresolved masses use each marginal's own complete word tapes.
/// Only the weighted setup and the observer are shared across the two runs.
pub proof fn operational<Z,L,R,P,U,A>(
    measured:app::World<L,u16,P,U,A>,normalized:app::World<R,Option<u16>,P,U,A>,
    st:source::Table<L,P,U,A>,ct:comparison::Table<R,P,U,A>,draw:compact_game::Use<R,U,A>,
    left:spec_fn(Z)->L,right:spec_fn(Z)->R,obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat)
    requires typed::extends(measured,st),typed::extends(normalized,ct),
    ensures ({
        let xs=sampling::trials(sampler(left),obs,horizon(d),setup);
        let ys=sampling::trials(sampler(right),obs,horizon(d),setup);
        let l=Counts{yes:source::accepting(st,xs),unknown:source::unresolved(st,xs)};
        let r=Counts{yes:comparison::accepting(ct,draw,ys),unknown:comparison::unresolved(ct,draw,ys)};
        let a=game::shared_bit::accepts(typed::draw_world(typed::lift(measured),|i:nat|i as u16),xs);
        let b=game::shared_bit::accepts(compact_game::per_round(typed::lift(normalized),draw),ys);
        let delta=a as int-b as int;
        let w=weight(setup)*weight(causal_coin_tree::fair(16*d));
        &&& weight(xs)==w && weight(ys)==w
        &&& l.yes<=a<=l.upper()<=w && r.yes<=b<=r.upper()<=w
        &&& signed_low(l,r)<=delta<=signed_high(l,r)
        &&& lower_abs(l,r)<=magnitude(delta)<=upper_abs(l,r)<=w
        &&& (lower_abs(l,r)>0)==(l.yes>r.upper() || r.yes>l.upper())
        &&& l.unknown==0 && r.unknown==0 ==>
            (signed_low(l,r)==delta && signed_high(l,r)==delta && lower_abs(l,r)==upper_abs(l,r))
    }),
{
    let xs=sampling::trials(sampler(left),obs,horizon(d),setup);let ys=sampling::trials(sampler(right),obs,horizon(d),setup);
    let l=Counts{yes:source::accepting(st,xs),unknown:source::unresolved(st,xs)};
    let r=Counts{yes:comparison::accepting(ct,draw,ys),unknown:comparison::unresolved(ct,draw,ys)};
    let f=|v:game::Trial<L,nat,P,U,A>|source::vote(st,v);
    let g=|v:game::Trial<R,nat,P,U,A>|comparison::vote(ct,draw,v);
    assert forall|v:game::Trial<L,nat,P,U,A>| (#[trigger] f(v)).unwrap_or(0)<=1 by {source::bit_vote(st,v);}
    assert forall|v:game::Trial<R,nat,P,U,A>| (#[trigger] g(v)).unwrap_or(0)<=1 by {}
    vote_mass(xs,f);vote_mass(ys,g);
    assert((|v:game::Trial<L,nat,P,U,A>|f(v).unwrap_or(0)) =~= (|v:game::Trial<L,nat,P,U,A>|source::vote(st,v).unwrap_or(0)));
    assert((|v:game::Trial<R,nat,P,U,A>|g(v).unwrap_or(0)) =~= (|v:game::Trial<R,nat,P,U,A>|comparison::vote(ct,draw,v).unwrap_or(0)));
    assert((|v:game::Trial<L,nat,P,U,A>|if f(v).is_none(){1nat}else{0nat}) =~=
        (|v:game::Trial<L,nat,P,U,A>|if source::vote(st,v).is_none(){1nat}else{0nat}));
    assert((|v:game::Trial<R,nat,P,U,A>|if g(v).is_none(){1nat}else{0nat}) =~=
        (|v:game::Trial<R,nat,P,U,A>|if comparison::vote(ct,draw,v).is_none(){1nat}else{0nat}));
    assert((|v:game::Trial<L,nat,P,U,A>|f(v).unwrap_or(0)) =~=
        (|v:game::Trial<L,nat,P,U,A>|comparison::vote(source::encoded(st),source::indexed(),v).unwrap_or(0)));
    assert((|v:game::Trial<L,nat,P,U,A>|if f(v).is_none(){1nat}else{0nat}) =~=
        (|v:game::Trial<L,nat,P,U,A>|if comparison::vote(source::encoded(st),source::indexed(),v).is_none(){1nat}else{0nat}));
    assert(l.upper()<=weight(xs));assert(r.upper()<=weight(ys));
    assert(records::world(st,measured) =~= measured);
    assert(records::world(ct,normalized) =~= normalized);
    source::weighted(st,measured,xs);comparison::weighted(ct,draw,normalized,ys);
    population_mass(left,obs,setup,d);population_mass(right,obs,setup,d);
    let a=game::shared_bit::accepts(typed::draw_world(typed::lift(measured),|i:nat|i as u16),xs);
    let b=game::shared_bit::accepts(compact_game::per_round(typed::lift(normalized),draw),ys);
    assert(source::world(st,measured) =~= typed::draw_world(typed::lift(measured),|i:nat|i as u16));
    assert(compact_game::per_round(typed::lift(records::world(ct,normalized)),draw) =~=
        compact_game::per_round(typed::lift(normalized),draw));
    assert(l.yes<=a<=l.upper());
    assert(r.yes<=b<=r.upper());
    bounds(a,b,l,r,weight(xs));
}
}
