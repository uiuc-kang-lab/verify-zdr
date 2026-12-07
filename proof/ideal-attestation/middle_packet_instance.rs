pub mod packet_instance {
use super::*;
use packet_reduction::{Reduction,Seed,product,world};
use packet_environment::PacketOracle;
use trial_sampling::{Horizon,trials};
use packet_math::{Assignment,signed,epsilon};
use checked_packet_expression::reported;
use query_driver::{Input,Snapshot};
use causal_coin_tree::Tape;
use confined_boundary::receipt_channel_hybrid::guess;
verus! {

// This order is checked against packet_advantage_inputs.COUNTS and the
// selected process's input-to-constructor map when staging the article.
pub open spec fn port(i:int)->Input{
    if i==0 {Input::InitiatorReceive} else if i==1 {Input::InitiatorSend}
    else if i==2 {Input::ResponderReceive} else if i==3 {Input::ResponderSend}
    else if i==4 {Input::InitiatorFirst} else if i==5 {Input::ResponderFlight} else {Input::InitiatorFinish}
}
pub open spec fn counts<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,
    ls:Law<L>,gs:Law<Seed<G>>,h:Horizon)->Seq<nat>{
    Seq::new(10,|i:int| if i<7 {d.channel_max(g0,g1,ls,gs,h,port(i))}
        else if i==7 {query_driver::positive(d.e as nat)}
        else if i==8 {1nat} else {query_driver::positive(query_driver::client_cap(d.e as nat,d.c as nat))})
}
pub open spec fn schedule<L,M,U,A,B,V>(d:Reduction<L,M,U,A,B,V>,h:Horizon)->Seq<nat>{
    Seq::new(10,|i:int| if i<7 {
        let k=query_driver::cap(port(i),d.e as nat,d.c as nat);if k<h.rounds{k}else{h.rounds}
    }else if i==7 {query_driver::positive(d.e as nat)}
    else if i==8 {1nat} else {query_driver::positive(query_driver::client_cap(d.e as nat,d.c as nat))})
}
pub proof fn uniform<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g:PacketOracle<G,u64>,
    l:L,s:Seed<G>,h:Horizon,b:Tape)
    ensures ({
        let q=schedule(d,h);let log=packet_environment::emitted(d.answers(g,l,s,h,b));
        &&& forall|j:int|0<=j<7 ==> query_driver::calls(log,port(j))<=#[trigger]q[j]
        &&& forall|i:int|0<=i<log.len() ==> (#[trigger]log[i]).context<q[7] && log[i].session<q[9]
        &&& query_driver::unique_lanes(log) && q[8]==1
    }),
{
    d.legal(g,l,s,h,b);
    let q=schedule(d,h);let log=packet_environment::emitted(d.answers(g,l,s,h,b));
    assert forall|j:int|0<=j<7 implies query_driver::calls(log,port(j))<=#[trigger]q[j] by {
        assert(query_driver::calls(log,port(j))<=query_driver::cap(port(j),d.e as nat,d.c as nat));
    }
    assert forall|i:int|0<=i<log.len() implies (#[trigger]log[i]).context<q[7] && log[i].session<q[9] by {
        assert(query_driver::fits(log[i],d.e as nat,d.c as nat));
    }
}
pub open spec fn domain(actual:Seq<nat>,q:Seq<nat>,maximum:Seq<nat>)->bool{
    &&& q.len()==10
    &&& forall|j:int|0<=j<7 ==> actual[j]<=(#[trigger]q[j])<=maximum[j]
    &&& q[7]==maximum[7] && q[8]==maximum[8] && q[9]==maximum[9]
}
pub proof fn resources<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,
    ls:Law<L>,gs:Law<Seed<G>>,h:Horizon)
    ensures ({
        let v=counts(d,g0,g1,ls,gs,h);let xs=trial_sampling::tickets(product(ls,gs),h.bits());
        &&& v.len()==10 && v[7]==query_driver::positive(d.e as nat) && v[8]==1 &&
            v[9]==query_driver::positive(query_driver::client_cap(d.e as nat,d.c as nat))
        &&& forall|j:int|0<=j<7 ==> #[trigger]v[j]<=query_driver::cap(port(j),d.e as nat,d.c as nat) && v[j]<=h.rounds
        &&& forall|i:int,j:int|0<=j<7 && 0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==>
            d.channel(g0,xs[i].0,h,port(j))<=#[trigger]v[j] && d.channel(g1,xs[i].0,h,port(j))<=v[j]
    }),
{
    let v=counts(d,g0,g1,ls,gs,h);let xs=trial_sampling::tickets(product(ls,gs),h.bits());
    assert forall|j:int|0<=j<7 implies #[trigger]v[j]<=query_driver::cap(port(j),d.e as nat,d.c as nat) && v[j]<=h.rounds by {
        d.channel_budget(g0,g1,ls,gs,h,port(j));
    }
    assert forall|i:int,j:int|0<=j<7 && 0<=i<xs.len() && (#[trigger]xs[i]).1>0 implies
        d.channel(g0,xs[i].0,h,port(j))<=#[trigger]v[j] && d.channel(g1,xs[i].0,h,port(j))<=v[j] by {
        d.channel_budget(g0,g1,ls,gs,h,port(j));
    }
}
pub open spec fn mass<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon)->nat{
    weight(trials(d.sampler(),d.strategies(),h,product(ls,gs)))
}
// These are the two remaining semantic CV inequalities, each for the same
// sealed runtime, where the second reducer complements its final bit.
pub open spec fn certified<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,
    ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,f:Assignment,r:Assignment,c:Assignment)->bool{
    let w=mass(d,ls,gs,h);let a=d.correct(g0,g1,ls,gs,h,false);let b=d.correct(g0,g1,ls,gs,h,true);
    let q=counts(d,g0,g1,ls,gs,h);
    &&& w>0 && c.counts.len()==10 && c.nums.len()==38
    &&& domain(q,f.counts,schedule(d,h)) && domain(q,r.counts,schedule(d,h))
    &&& f.covered_by(c) && r.covered_by(c)
    &&& signed(a,b,w,reported(f.counts,f.nums),f.den)
    &&& signed(b,a,w,reported(r.counts,r.nums),r.den)
}
pub open spec fn allowance(w:nat,c:Assignment)->nat{epsilon(w,reported(c.counts,c.nums),c.den)}
pub proof fn signed_bound<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,
    ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,f:Assignment,r:Assignment,c:Assignment)
    requires certified(d,g0,g1,ls,gs,h,f,r,c),
    ensures ({
        let w=mass(d,ls,gs,h);let e=allowance(w,c);
        &&& d.correct(g0,g1,ls,gs,h,false)<=w+e && d.correct(g0,g1,ls,gs,h,true)<=w+e
        &&& e<=w
    }),
{
    let common=trials(d.sampler(),d.strategies(),h,product(ls,gs));let w=weight(common);
    let x=shared_bit::accepts(world(d.plan,d.publish,g0),common);
    let y=shared_bit::accepts(world(d.plan,d.publish,g1),common);
    d.observer_mass(g0,ls,gs,h);d.observer_mass(g1,ls,gs,h);
    assert(x<=w && y<=w);
    assert(d.correct(g0,g1,ls,gs,h,false)==guess(x,y,w));
    assert(d.correct(g0,g1,ls,gs,h,true)==guess(y,x,w));
    resources(d,g0,g1,ls,gs,h);
    checked_packet_expression::bound(f,r,c,x,y,w);
}
// Positive tickets of the abstract law must have native realizations. Actual
// efficient, correctly distributed initialization is a separate CV obligation.
pub open spec fn realizable<L,V,G,F:packet_reduction::Builder<L,V>,
    P0:packet_environment::PacketPort<State=G>,P1:packet_environment::PacketPort<State=G>>(
    ls:Law<L>,gs:Law<Seed<G>>,h:Horizon)->bool{
    &&& h.rounds<=usize::MAX && h.bits_per_round<=usize::MAX && h.bits()<=usize::MAX
    &&& forall|i:int|0<=i<ls.len() && (#[trigger]ls[i]).1>0 ==>
        exists|native:&F::Local| #[trigger]F::seed(native)==ls[i].0
    &&& forall|i:int|0<=i<gs.len() && (#[trigger]gs[i]).1>0 ==> ({
        let s=gs[i].0;
        &&& s.words.len()>=h.rounds
        &&& exists|p:P0| #[trigger]p.state()==s.inner
        &&& exists|p:P1| #[trigger]p.state()==s.inner
        &&& exists|w:Vec<u64>| #[trigger]w@==s.words
    })
}
pub proof fn application<L,M,U,A,B,V,G,S,R,C,T,F:packet_reduction::Builder<L,V,M=M,U=U,A=A,B=B>,
    P0:packet_environment::PacketPort<State=G>,P1:packet_environment::PacketPort<State=G>>(d:Reduction<L,M,U,A,B,V>,
    left:joint_bound::Plan<(L,Seed<G>),S,((M,Snapshot),Seed<G>),C,(u64,u64),V,U,A>,
    right:joint_bound::Plan<(L,Seed<G>),R,((M,Snapshot),Seed<G>),T,(u64,u64),V,U,A>,
    g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,f:Assignment,r:Assignment,c:Assignment)
    requires d==F::config(),g0==P0::game(),g1==P1::game(),
        certified(d,g0,g1,ls,gs,h,f,r,c),weight(product(ls,gs))>0,
        realizable::<L,V,G,F,P0,P1>(ls,gs,h),
        left.arm.width==h.bits_per_round,right.arm.width==h.bits_per_round,
        left.arm.observer==d.strategies(),right.arm.observer==d.strategies(),
        left.arm.game==d.sampler(),right.arm.game==d.sampler(),
        left.arm.right==world(d.plan,d.publish,g0),right.arm.right==world(d.plan,d.publish,g1),
        forall|k:nat|k<h.rounds ==> #[trigger]left.ready(product(ls,gs),k),
        forall|k:nat|k<h.rounds ==> #[trigger]right.ready(product(ls,gs),k),
    ensures ({
        let set=product(ls,gs);let w=mass(d,ls,gs,h);let a=left.arm;let b=right.arm;
        let live=trials(a.source,a.observer,h,set);let ideal=trials(b.source,b.observer,h,set);
        let x=shared_bit::accepts(a.left,live);let y=shared_bit::accepts(b.left,ideal);
        let budget=left.limit(set,h.rounds)+allowance(w,c)+right.limit(set,h.rounds);
        &&& w==weight(live) && w==weight(ideal) && w==(weight(ls)*weight(gs))*finite_oracle::power(2,h.bits())
        &&& x<=y+budget && y<=x+budget && guess(x,y,w)<=w+budget && guess(y,x,w)<=w+budget
    }),
{
    let set=product(ls,gs);let w=mass(d,ls,gs,h);
    signed_bound(d,g0,g1,ls,gs,h,f,r,c);packet_reduction::product_mass(ls,gs);
    trial_sampling::ticket_weight(set,h.bits());causal_coin_tree::fair_support(h.bits());
    weighted_push(trial_sampling::tickets(set,h.bits()),|z:((L,Seed<G>),Tape)|trial_sampling::sample(d.sampler(),d.strategies(),h,z.0,z.1),|_|1nat);
    assert(w==weight(set)*finite_oracle::power(2,h.bits()));
    d.application(left,right,g0,g1,ls,gs,h,allowance(w,c));
}
}
}
