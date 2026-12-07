//! Finite coupling for a withheld pipe driven by one online public schedule.
use crate::{mailbox_pipe as fifo, read_risk as risk, staged_receipt_gate as gate};
use vstd::prelude::*;

verus! {

pub type Output<H> = (H, fifo::Return, bool);
pub type Law<A,K,H> = spec_fn(K, Seq<A>, Option<(bool,nat)>) -> Output<H>;

// Public inputs at reached probes, with the index of the first probe at which
// the qualified receipt is available. Its absolute timestamp stays hidden
// until that index. The deployment must supply the authorized input process.
pub struct Inputs<A> {
    pub public:spec_fn(nat)->A, pub receipt:Option<(nat,bool,nat)>,
}
pub open spec fn disclosure<A>(inputs:Inputs<A>,at:nat)->Option<(bool,nat)> {
    match inputs.receipt {Some((index,b,t)) if index<=at=>Some((b,t)),_=>None}
}
pub open spec fn schedule<A,K,H>(law:Law<A,K,H>,coin:K,inputs:Inputs<A>)->spec_fn(nat)->Output<H> {
    |at:nat|law(coin,Seq::new(at+1,|i:int|(inputs.public)(i as nat)),disclosure(inputs,at))
}

pub proof fn causal_at_probe<A,K,H>(law:Law<A,K,H>,coin:K,a:Inputs<A>,b:Inputs<A>,at:nat)
    requires forall|i:nat|i<=at ==> #[trigger] (a.public)(i)==(b.public)(i),
        disclosure(a,at)==disclosure(b,at),
    ensures schedule(law,coin,a)(at)==schedule(law,coin,b)(at),
{
    assert(Seq::new(at+1,|i:int|(a.public)(i as nat)) =~=
           Seq::new(at+1,|i:int|(b.public)(i as nat)));
}

#[verifier::reject_recursive_types(H)]
pub struct Real<H,C> {
    pub arm:gate::Arm<H>, pub holders:gate::PipeHistory<H>, pub retained:C,
}
pub struct Context<A,C> { pub inputs:Inputs<A>, pub retained:C }

pub open spec fn actual<H,C>(x:Real<H,C>,n:nat,reader:spec_fn(C)->fifo::Reader<H>)->fifo::History<H> {
    fifo::transcript(seq![],0,x.arm.body,n,reader(x.retained),gate::descriptor_driver(x.arm,x.holders))
}
pub open spec fn simulated<H,A,K,C>(x:Context<A,C>,k:K,law:Law<A,K,H>,n:nat,
    reader:spec_fn(C)->fifo::Reader<H>)->fifo::History<H> {
    fifo::transcript(seq![],0,seq![],n,reader(x.retained),gate::guard_driver(schedule(law,k,x.inputs)))
}

pub open spec fn audit<H,A,K,C>(x:Real<H,C>,y:Context<A,C>,k:K,law:Law<A,K,H>,n:nat,
    reader:spec_fn(C)->fifo::Reader<H>)->Option<bool> {
    let p=x.holders;
    if x.retained!=y.retained || p.writer==p.guard || !p.initial.contains(p.writer) ||
        p.initial.contains(p.guard) {None} else {
        gate::compare_withheld_guard(x.arm,p,seq![],n,reader(x.retained),schedule(law,k,y.inputs))
    }
}
pub proof fn audited_test_view<H,A,K,C>(x:Real<H,C>,y:Context<A,C>,k:K,law:Law<A,K,H>,n:nat,
    reader:spec_fn(C)->fifo::Reader<H>)
    ensures audit(x,y,k,law,n,reader) matches Some(equal) ==> equal==
        ((x.retained,actual(x,n,reader))==(y.retained,simulated(y,k,law,n,reader))),
{
    if audit(x,y,k,law,n,reader).is_some() {
        gate::stopped_withheld_guard(x.arm,x.holders,seq![],n,reader(x.retained),schedule(law,k,y.inputs));
    }
}

// The ideal index enumerates all environment cases crossed with ALL private
// simulator coins. The ideal marginal is their product even when the proof
// chooses a different partial coupling for each environment strategy.
pub open spec fn product(context:spec_fn(nat)->real,coins:spec_fn(nat)->real,k:nat)
    ->spec_fn(nat)->real {
    |j:nat|context(j/k)*coins(j%k)
}

proof fn product_row(c:nat,k:nat,length:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires k>0,length<=k,
    ensures risk::sum(c*k+length,product(p,q,k))==risk::sum(c*k,product(p,q,k))+p(c)*risk::sum(length,q),
    decreases length,
{
    if length>0 {
        let i=(length-1) as nat;let j=c*k+i;
        product_row(c,k,i,p,q);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(j as int,k as int,c as int,i as int);
        assert(risk::sum(c*k+length,product(p,q,k))==risk::sum(j,product(p,q,k))+p(c)*q(i));
        assert(p(c)*(risk::sum(i,q)+q(i))==p(c)*risk::sum(i,q)+p(c)*q(i)) by(nonlinear_arith);
    }
}

pub proof fn product_total(c:nat,k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires k>0,
    ensures risk::sum(c*k,product(p,q,k))==risk::sum(c,p)*risk::sum(k,q),
    decreases c,
{
    if c>0 {
        let i=(c-1) as nat;
        product_total(i,k,p,q);
        product_row(i,k,k,p,q);
        assert(i*k+k==c*k) by(nonlinear_arith) requires i+1==c;
        assert((risk::sum(i,p)+p(i))*risk::sum(k,q)==risk::sum(i,p)*risk::sum(k,q)+p(i)*risk::sum(k,q))
            by(nonlinear_arith);
    }
}

// A certified pair either has the same stopped history or observes a
// surviving writer. Every partial-coupling atom outside these two events
// is covered by the remaining unit mass.
pub proof fn audit_mass(m:nat,w:spec_fn(nat)->real,outcome:spec_fn(nat)->Option<bool>)
    ensures risk::event_mass(m,w,|i:nat|outcome(i).is_some())==
        risk::avg(m,w,|i:nat|if outcome(i)==Some(true) {1real} else {0real})+
        risk::event_mass(m,w,|i:nat|outcome(i)==Some(false)),
    decreases m,
{
    if m>0 {
        let i=(m-1) as nat;
        audit_mass(i,w,outcome);
        match outcome(i) {Some(true)=>{},Some(false)=>{},None=>{}}
    }
}

pub proof fn stopped_advantage<H,A,K,C>(
    nr:nat,nc:nat,nk:nat,m:nat,real_mass:spec_fn(nat)->real,context_mass:spec_fn(nat)->real,
    coin_mass:spec_fn(nat)->real,pair_mass:spec_fn(nat)->real,left:spec_fn(nat)->nat,right:spec_fn(nat)->nat,
    trials:spec_fn(nat)->Real<H,C>,context:spec_fn(nat)->Context<A,C>,coins:spec_fn(nat)->K,
    law:Law<A,K,H>,n:nat,reader:spec_fn(C)->fifo::Reader<H>,test:spec_fn(C,fifo::History<H>)->bool)
    requires nk>0, risk::sum(nr,real_mass)==1real, risk::sum(nc,context_mass)==1real,
        risk::sum(nk,coin_mass)==1real,
        forall|i:nat|i<nc ==> #[trigger] context_mass(i)>=0real,
        forall|i:nat|i<nk ==> #[trigger] coin_mass(i)>=0real,
        forall|i:nat|i<nr ==> risk::projected_mass(m,pair_mass,left,i)<=#[trigger] real_mass(i),
        forall|i:nat|i<nc*nk ==> risk::projected_mass(m,pair_mass,right,i)<=#[trigger] product(context_mass,coin_mass,nk)(i),
        forall|i:nat|i<m ==> #[trigger] pair_mass(i)>=0real && left(i)<nr && right(i)<nc*nk,
    ensures ({
        let x=|i:nat|if test(trials(i).retained,actual(trials(i),n,reader)) {1real} else {0real};
        let y=|j:nat|if test(context(j/nk).retained,simulated(context(j/nk),coins(j%nk),law,n,reader)) {1real} else {0real};
        let matched=|i:nat|if audit(trials(left(i)),context(right(i)/nk),coins(right(i)%nk),law,n,reader)==Some(true)
            {1real} else {0real};
        let limit=1real-risk::avg(m,pair_mass,matched);
        let gap=risk::avg(nr,real_mass,x)-risk::avg(nc*nk,product(context_mass,coin_mass,nk),y);
        let outcome=|i:nat|audit(trials(left(i)),context(right(i)/nk),coins(right(i)%nk),law,n,reader);
        let uncovered=1real-risk::event_mass(m,pair_mass,|i:nat|outcome(i).is_some());
        let exposed=risk::event_mass(m,pair_mass,|i:nat|outcome(i)==Some(false));
        &&& -limit<=gap<=limit
        &&& limit==uncovered+exposed
    })
{
    let x=|i:nat|if test(trials(i).retained,actual(trials(i),n,reader)) {1real} else {0real};
    let y=|j:nat|if test(context(j/nk).retained,simulated(context(j/nk),coins(j%nk),law,n,reader)) {1real} else {0real};
    let good=|i:nat|audit(trials(left(i)),context(right(i)/nk),coins(right(i)%nk),law,n,reader)==Some(true);
    let cost=|i:nat|if good(i) {0real} else {1real};
    assert forall|i:nat|i<m implies #[trigger] pair_mass(i)>=0real && left(i)<nr && right(i)<nc*nk &&
        -cost(i)<=x(left(i))-y(right(i))<=cost(i) by {
        if good(i) {
            audited_test_view(trials(left(i)),context(right(i)/nk),coins(right(i)%nk),law,n,reader);
        }
    }
    product_total(nc,nk,context_mass,coin_mass);
    risk::transport_bound(nr,nc*nk,m,real_mass,product(context_mass,coin_mass,nk),pair_mass,left,right,x,y,cost);
    let matched=|i:nat|if audit(trials(left(i)),context(right(i)/nk),coins(right(i)%nk),law,n,reader)==Some(true)
        {1real} else {0real};
    assert((|i:nat|1real-cost(i)) =~= matched);
    let outcome=|i:nat|audit(trials(left(i)),context(right(i)/nk),coins(right(i)%nk),law,n,reader);
    audit_mass(m,pair_mass,outcome);
    assert((|i:nat|if outcome(i)==Some(true) {1real} else {0real}) =~= matched);
}

}
