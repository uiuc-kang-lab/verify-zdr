//! Necessary cross-input bound for any one online public simulator.
use crate::{joint as j,read_risk as risk,receipt_time_profile as receipt,isolated_application as app};
use vstd::prelude::*;

verus! {
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(D)]
#[verifier::reject_recursive_types(L)]
pub struct Simulator<F,M,K,T,P,U,A,D,L> {
    pub propose:j::Propose<M,A,T,D>,pub functionality:j::Functionality<F,U,A,D,K,L>,
    pub publish:j::Publish<M,A,D,L,T,P>,pub host:j::Host<P,A>,
}
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
pub struct Trial<F,M,K,T,P,U> {
    pub state:(F,M),pub history:j::History<P>,pub env:j::Env<P,U>,pub tape:Seq<(K,T)>,
}
pub open spec fn halted<F,M,K,T,P,U>(x:Trial<F,M,K,T,P,U>)->bool {
    x.tape.len()==0 || (x.env)(x.history).is_none()
}
pub open spec fn next<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,x:Trial<F,M,K,T,P,U>)
    ->Trial<F,M,K,T,P,U> {
    let w=j::ideal(s.propose,s.functionality,s.publish);
    let z=j::advance(w,s.host,x.state,x.history,(x.env)(x.history).unwrap(),x.tape[0]);
    Trial{state:z.0,history:x.history.push(z.1),tape:x.tape.skip(1),..x}
}
// Inputs, private deliveries, functionality state, and private coins may differ.
// Public feedback or different stopping decisions are charged when reached.
pub open spec fn comparable<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,
    x:Trial<F,M,K,T,P,U>,y:Trial<F,M,K,T,P,U>)->bool decreases x.tape.len() {
    if halted(x) || halted(y) {halted(x) && halted(y)} else {
        let u=(x.env)(x.history).unwrap();let v=(y.env)(y.history).unwrap();
        let a=(s.host)(j::host_history(x.history),u.1);
        let t=x.tape[0].1;
        let d=(s.propose)(x.state.1,a,t);
        &&& u.1==v.1 && t==y.tape[0].1
        &&& (s.functionality)(x.state.0,u.0,a,d,x.tape[0].0).1==
            (s.functionality)(y.state.0,v.0,a,d,y.tape[0].0).1
        &&& comparable(s,next(s,x),next(s,y))
    }
}
pub open spec fn view<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,
    x:Trial<F,M,K,T,P,U>)->j::HostHistory<P> {
    j::host_history(j::run(j::ideal(s.propose,s.functionality,s.publish),x.env,s.host,x.state,x.history,x.tape))
}
proof fn append_public<P>(h:j::History<P>,row:j::Round<P>)
    ensures j::host_history(h.push(row))==j::host_history(h).push((row.signal,row.public)),
{assert(j::host_history(h.push(row)) =~= j::host_history(h).push((row.signal,row.public)));}

pub proof fn host_prefix<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,
    x:Trial<F,M,K,T,P,U>,y:Trial<F,M,K,T,P,U>)
    requires comparable(s,x,y),x.state.1==y.state.1,j::host_history(x.history)==j::host_history(y.history),
    ensures view(s,x)==view(s,y),
    decreases x.tape.len(),
{
    if !halted(x) && !halted(y) {
        let u=(x.env)(x.history).unwrap();let v=(y.env)(y.history).unwrap();
        let a=(s.host)(j::host_history(x.history),u.1);
        j::simulator_inputs(s.propose,s.functionality,s.publish,x.state.0,y.state.0,x.state.1,
            u.0,v.0,a,x.tape[0].0,y.tape[0].0,x.tape[0].1);
        let l=next(s,x);let r=next(s,y);
        let world=j::ideal(s.propose,s.functionality,s.publish);
        let left=j::advance(world,s.host,x.state,x.history,u,x.tape[0]).1;
        let right=j::advance(world,s.host,y.state,y.history,v,y.tape[0]).1;
        assert(left.public==right.public && left.signal==right.signal);
        append_public(x.history,left);append_public(y.history,right);
        host_prefix(s,l,r);
    }
}
pub type ReceiptSim<R,M,K,T,P,A,O>=Simulator<receipt::Ideal<R>,M,K,T,P,Seq<u8>,A,
    app::Action<O>,(Option<bool>,receipt::Stamp)>;
pub type ReceiptTrial<R,M,K,T,P>=Trial<receipt::Ideal<R>,M,K,T,P,Seq<u8>>;

// Before the first Cut the genuine functionality cannot release either the
// bit or a qualified timestamp, even when its receiver returns a candidate.
pub open spec fn before_cut<R,M,K,T,P,A,O>(s:ReceiptSim<R,M,K,T,P,A,O>,
    x:ReceiptTrial<R,M,K,T,P>,y:ReceiptTrial<R,M,K,T,P>)->bool decreases x.tape.len() {
    if halted(x) || halted(y) {halted(x) && halted(y)} else {
        let u=(x.env)(x.history).unwrap();let v=(y.env)(y.history).unwrap();
        let a=(s.host)(j::host_history(x.history),u.1);
        &&& u.1==v.1 && x.tape[0].1==y.tape[0].1
        &&& (s.propose)(x.state.1,a,x.tape[0].1).op!=app::Op::Cut
        &&& before_cut(s,next(s,x),next(s,y))
    }
}
pub proof fn before_first_release<R,M,K,T,P,A,O>(s:ReceiptSim<R,M,K,T,P,A,O>,
    x:ReceiptTrial<R,M,K,T,P>,y:ReceiptTrial<R,M,K,T,P>,recv:receipt::Receiver<R,A,O,K>,
    eval:app::Eval<K>,done:app::Finish<K>,owner:j::Address)
    requires s.functionality==receipt::trusted(recv,eval,done,owner),
        x.state.0.bit.is_none(),y.state.0.bit.is_none(),before_cut(s,x,y),
        x.state.1==y.state.1,j::host_history(x.history)==j::host_history(y.history),
    ensures comparable(s,x,y),view(s,x)==view(s,y),
    decreases x.tape.len(),
{
    if !halted(x) && !halted(y) {
        let u=(x.env)(x.history).unwrap();let v=(y.env)(y.history).unwrap();
        let a=(s.host)(j::host_history(x.history),u.1);
        let e=(s.propose)(x.state.1,a,x.tape[0].1);
        assert((s.functionality)(x.state.0,u.0,a,e,x.tape[0].0).1==(None,None));
        assert((s.functionality)(y.state.0,v.0,a,e,y.tape[0].0).1==(None,None));
        let w=j::ideal(s.propose,s.functionality,s.publish);
        let l=j::advance(w,s.host,x.state,x.history,u,x.tape[0]).1;
        let r=j::advance(w,s.host,y.state,y.history,v,y.tape[0]).1;
        j::simulator_inputs(s.propose,s.functionality,s.publish,x.state.0,y.state.0,x.state.1,
            u.0,v.0,a,x.tape[0].0,y.tape[0].0,x.tape[0].1);
        append_public(x.history,l);append_public(y.history,r);
        before_first_release(s,next(s,x),next(s,y),recv,eval,done,owner);
    }
    host_prefix(s,x,y);
}
pub open spec fn hit<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,
    x:Trial<F,M,K,T,P,U>,test:spec_fn(j::HostHistory<P>)->bool)->real {
    if test(view(s,x)) {1real} else {0real}
}
pub open spec fn cost<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,
    x:Trial<F,M,K,T,P,U>,y:Trial<F,M,K,T,P,U>)->real {
    if x.state.1==y.state.1 && j::host_history(x.history)==j::host_history(y.history) &&
        comparable(s,x,y) {0real} else {1real}
}

// Same simulator seeds and public actions through the pre-cut stop may be
// indexed once. This direct form requires no partial-transport bookkeeping.
pub proof fn before_cut_rates<R,M,K,T,P,A,O>(s:ReceiptSim<R,M,K,T,P,A,O>,
    x:spec_fn(nat)->ReceiptTrial<R,M,K,T,P>,y:spec_fn(nat)->ReceiptTrial<R,M,K,T,P>,
    recv:receipt::Receiver<R,A,O,K>,eval:app::Eval<K>,done:app::Finish<K>,owner:j::Address,
    test:spec_fn(j::HostHistory<P>)->bool,n:nat,p:spec_fn(nat)->real)
    requires s.functionality==receipt::trusted(recv,eval,done,owner),
        forall|i:nat| i<n ==> ({
            let a=#[trigger] x(i);let b=y(i);
            &&& a.state.0.bit.is_none() && b.state.0.bit.is_none()
            &&& a.state.1==b.state.1 && j::host_history(a.history)==j::host_history(b.history)
            &&& before_cut(s,a,b)
        }),
    ensures risk::avg(n,p,|i:nat|hit(s,x(i),test))==risk::avg(n,p,|i:nat|hit(s,y(i),test)),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        before_first_release(s,x(i),y(i),recv,eval,done,owner);
        before_cut_rates(s,x,y,recv,eval,done,owner,test,i,p);
    }
}

// A common real-vs-ideal bound on two retained inputs has to pay the
// separation of the two real host tests, less any justified ideal mismatch.
// The left/right test is the same event, without access to the input label.
pub proof fn necessary<F,M,K,T,P,U,A,D,L>(s:Simulator<F,M,K,T,P,U,A,D,L>,
    test:spec_fn(j::HostHistory<P>)->bool,x:spec_fn(nat)->Trial<F,M,K,T,P,U>,
    y:spec_fn(nat)->Trial<F,M,K,T,P,U>,a:nat,b:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    m:nat,w:spec_fn(nat)->real,li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat,
    real_left:real,real_right:real,eps:real)
    requires risk::sum(a,p)==1real,risk::sum(b,q)==1real,
        forall|i:nat| i<a ==> risk::projected_mass(m,w,li,i)<=#[trigger] p(i),
        forall|i:nat| i<b ==> risk::projected_mass(m,w,ri,i)<=#[trigger] q(i),
        forall|k:nat| k<m ==> 0real<=#[trigger] w(k) && li(k)<a && ri(k)<b,
        -eps<=real_left-risk::avg(a,p,|i:nat|hit(s,x(i),test))<=eps,
        -eps<=real_right-risk::avg(b,q,|i:nat|hit(s,y(i),test))<=eps,
    ensures ({
        let residual=1real-risk::avg(m,w,|k:nat|1real-cost(s,x(li(k)),y(ri(k))));
        -2real*eps-residual<=real_left-real_right<=2real*eps+residual
    }),
{
    let xx=|i:nat|hit(s,x(i),test);let yy=|i:nat|hit(s,y(i),test);
    let ee=|k:nat|cost(s,x(li(k)),y(ri(k)));
    assert forall|k:nat|k<m implies 0real<=#[trigger] w(k) && li(k)<a && ri(k)<b &&
        -ee(k)<=xx(li(k))-yy(ri(k))<=ee(k) by {
        if ee(k)==0real {host_prefix(s,x(li(k)),y(ri(k)));}
    }
    risk::transport_bound(a,b,m,p,q,w,li,ri,xx,yy,ee);
    assert((|k:nat|1real-ee(k)) =~= (|k:nat|1real-cost(s,x(li(k)),y(ri(k)))));
    assert(xx =~= (|i:nat|hit(s,x(i),test)));
    assert(yy =~= (|i:nat|hit(s,y(i),test)));
}


spec fn unit_reward()->spec_fn(nat)->real {|_:nat|1real}

// Disjoint guesses can spend a public transcript's mass at most once,
// including when the classifier sometimes abstains (an out-of-range bin).
#[verifier::auto_ext_equal(assert, ensures)]
proof fn guess_budget(n:nat,seeds:nat,p:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    real_rate:spec_fn(nat)->real,eps:real)
    requires forall|i:nat|i<n ==> #[trigger] real_rate(i)<=risk::projected_mass(seeds,p,bin,i)+eps,
    ensures risk::sum(n,real_rate)<=risk::projected_reward(n,seeds,p,bin,unit_reward())+(n as real)*eps,
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        guess_budget(i,seeds,p,bin,real_rate,eps);
        risk::reward_bin(i,seeds,p,bin,unit_reward());
        assert(risk::sum(i,real_rate)<=risk::projected_reward(i,seeds,p,bin,unit_reward())+(i as real)*eps);
        assert(risk::sum(n,real_rate)==risk::sum(i,real_rate)+real_rate(i));
        assert(real_rate(i)<=risk::projected_mass(seeds,p,bin,i)+eps);
        assert(n==i+1);
        assert(risk::projected_reward(n,seeds,p,bin,unit_reward())==
            risk::projected_reward(i,seeds,p,bin,unit_reward())+risk::projected_mass(seeds,p,bin,i));
        assert((n as real)*eps==(i as real)*eps+eps) by(nonlinear_arith)
            requires n==i+1;
        assert(risk::sum(n,real_rate)<=risk::projected_reward(n,seeds,p,bin,unit_reward())+(n as real)*eps);
    } else {
        risk::reward_bin(0,seeds,p,bin,unit_reward());
        assert(risk::sum(n,real_rate)==0real);
    }
}

// Index protected inputs privately. Each test scores one label from the
// same host-only classifier. Couple the ideal pre-cut paths to one reference
// input per seed, with the same simulator state, coins and public signals.
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn before_cut_classifier<R,M,K,T,P,A,O>(s:ReceiptSim<R,M,K,T,P,A,O>,
    base:spec_fn(nat)->ReceiptTrial<R,M,K,T,P>,trial:spec_fn(nat,nat)->ReceiptTrial<R,M,K,T,P>,
    recv:receipt::Receiver<R,A,O,K>,eval:app::Eval<K>,done:app::Finish<K>,owner:j::Address,
    guess:spec_fn(j::HostHistory<P>)->nat,n:nat,seeds:nat,p:spec_fn(nat)->real,
    real_rate:spec_fn(nat)->real,eps:real)
    requires s.functionality==receipt::trusted(recv,eval,done,owner),risk::sum(seeds,p)==1real,
        forall|k:nat|k<seeds ==> #[trigger] p(k)>=0real,
        forall|i:nat,k:nat|i<n && k<seeds ==> {
            let a=#[trigger] trial(i,k);let b=base(k);
            &&& a.state.0.bit.is_none() && b.state.0.bit.is_none()
            &&& a.state.1==b.state.1 && j::host_history(a.history)==j::host_history(b.history)
            &&& before_cut(s,a,b)
        },
        forall|i:nat|i<n ==> #[trigger] real_rate(i)<=eps+risk::event_mass(seeds,p,
            |k:nat|guess(view(s,trial(i,k)))==i),
    ensures risk::sum(n,real_rate)<=1real+(n as real)*eps,
{
    let bin=|k:nat|guess(view(s,base(k)));
    assert forall|i:nat|i<n implies #[trigger] real_rate(i)<=risk::projected_mass(seeds,p,bin,i)+eps by {
        let actual=|k:nat|if guess(view(s,trial(i,k)))==i {p(k)} else {0real};
        let reference=|k:nat|if bin(k)==i {p(k)} else {0real};
        assert forall|k:nat|k<seeds implies #[trigger] actual(k)==reference(k) by {
            before_first_release(s,trial(i,k),base(k),recv,eval,done,owner);
        }
        risk::finite_terms(seeds,actual,reference);
        let event=|k:nat|guess(view(s,trial(i,k)))==i;
        assert(real_rate(i)<=eps+risk::event_mass(seeds,p,event));
        assert(actual =~= (|k:nat|if event(k) {p(k)} else {0real}));
        assert(reference =~= (|k:nat|if (|j:nat|bin(j)==i)(k) {p(k)} else {0real}));
        assert(risk::sum(seeds,actual)==risk::event_mass(seeds,p,event));
        assert(risk::sum(seeds,reference)==risk::projected_mass(seeds,p,bin,i));
    }
    guess_budget(n,seeds,p,bin,real_rate,eps);
    let within=|k:nat|if bin(k)<n {p(k)*1real} else {0real};
    let one=unit_reward();
    assert(within =~= (|k:nat|if bin(k)<n {p(k)*one(bin(k))} else {0real}));
    assert(risk::projected_reward(n,seeds,p,bin,one)==risk::sum(seeds,within));
    risk::sum_order(seeds,within,p);
}
}
