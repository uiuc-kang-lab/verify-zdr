// A weighted initial setup and fresh fair randomness for each bounded run.
include!("joint_game.rs");
pub mod causal_coin_tree;
pub mod trial_sampling {
use super::*;
use super::causal_coin_tree::{Tape, Mask, fair, transform, fair_support, fair_transform};
use shared_bit::{accepts, driver, identical_law, loss, passes, Prepare, Finish, Oracle};
use confined_boundary::receipt_channel_hybrid::guess;
verus! {

#[verifier::reject_recursive_types(P)]
pub struct Strategies<P,U,A> {
    pub env: Env<P,U>,
    pub host: Host<P,A>,
    pub test: Test<P>,
}
#[verifier::reject_recursive_types(Z)]
pub struct Sampling<Z,S,C> {
    pub initial: spec_fn(Z)->S,
    pub draw: spec_fn(Z,int,Tape)->C,
}
pub struct Horizon { pub rounds:nat, pub bits_per_round:nat }
impl Horizon {
    pub open spec fn bits(self)->nat {self.rounds*self.bits_per_round}
}
pub type Observer<Z,P,U,A> = spec_fn(Z)->Strategies<P,U,A>;
pub type Policy<Z> = spec_fn(Z)->Mask;

pub open spec fn sample<Z,S,C,P,U,A>(p:Sampling<Z,S,C>, obs:Observer<Z,P,U,A>,
    h:Horizon, z:Z, raw:Tape)->Trial<S,C,P,U,A> {
    let strategies=obs(z);
    Trial { env:strategies.env, host:strategies.host, test:strategies.test, state:(p.initial)(z),
        tape:Seq::new(h.rounds, |i:int| (p.draw)(z,i,raw.take((i+1)*h.bits_per_round as int))) }
}

// The two columns use identical strategies chosen at setup. One column consumes
// the causally transformed tape. The game column consumes fresh bits directly.
pub open spec fn coupled<Z,S,R,C,T,P,U,A>(s:Sampling<Z,S,C>,r:Sampling<Z,R,T>,
    obs:Observer<Z,P,U,A>,mask:Policy<Z>, h:Horizon, z:Z, raw:Tape)->Pair<S,R,C,T,P,U,A> {
    let x=sample(s,obs,h,z,transform(mask(z),raw));
    let y=sample(r,obs,h,z,raw);
    Pair {env:x.env,host:x.host,test:x.test,left:x.state,right:y.state,
        tape:Seq::new(h.rounds,|i:int| (x.tape[i],y.tape[i]))}
}
proof fn columns<Z,S,R,C,T,P,U,A>(s:Sampling<Z,S,C>,r:Sampling<Z,R,T>,
    obs:Observer<Z,P,U,A>,mask:Policy<Z>,h:Horizon,z:Z,raw:Tape)
    ensures ltrial(coupled(s,r,obs,mask,h,z,raw))==sample(s,obs,h,z,transform(mask(z),raw)),
        rtrial(coupled(s,r,obs,mask,h,z,raw))==sample(r,obs,h,z,raw),
{
    let p=coupled(s,r,obs,mask,h,z,raw);
    assert(ltrial(p).tape =~= sample(s,obs,h,z,transform(mask(z),raw)).tape);
    assert(rtrial(p).tape =~= sample(r,obs,h,z,raw).tape);
}

// Extending the random tape cannot revise a coin already supplied to a round.
pub proof fn online_columns<Z,S,R,C,T,P,U,A>(s:Sampling<Z,S,C>,r:Sampling<Z,R,T>,obs:Observer<Z,P,U,A>,
    mask:Policy<Z>,h:Horizon,z:Z,raw:Tape,other:Tape,k:nat)
    requires k<=h.rounds,raw.len()==h.bits(),other.len()==h.bits(),
        raw.take((k*h.bits_per_round) as int)==other.take((k*h.bits_per_round) as int),
    ensures coupled(s,r,obs,mask,h,z,raw).tape.take(k as int)
        ==coupled(s,r,obs,mask,h,z,other).tape.take(k as int),
{
    let cut=(k*h.bits_per_round) as int;
    assert(0<=cut<=raw.len()) by(nonlinear_arith)
        requires 0<=k<=h.rounds,0<=h.bits_per_round,cut==k*h.bits_per_round,raw.len()==h.rounds*h.bits_per_round;
    causal_coin_tree::prefix(mask(z),raw,cut);
    causal_coin_tree::prefix(mask(z),other,cut);
    causal_coin_tree::inverse(mask(z),raw); causal_coin_tree::inverse(mask(z),other);
    let a=transform(mask(z),raw); let b=transform(mask(z),other);
    assert(a.take(cut)==b.take(cut));
    assert forall|i:int| 0<=i<k implies
        #[trigger] coupled(s,r,obs,mask,h,z,raw).tape[i]==coupled(s,r,obs,mask,h,z,other).tape[i] by {
        let end=(i+1)*h.bits_per_round as int;
        assert(0<=end<=cut) by(nonlinear_arith) requires 0<=i<k, 0<=h.bits_per_round, end==(i+1)*h.bits_per_round, cut==k*h.bits_per_round;
        assert(raw.take(end) =~= raw.take(cut).take(end));
        assert(other.take(end) =~= other.take(cut).take(end));
        assert(a.take(end) =~= a.take(cut).take(end));
        assert(b.take(end) =~= b.take(cut).take(end));
    }
    assert(coupled(s,r,obs,mask,h,z,raw).tape.take(k as int)
        =~= coupled(s,r,obs,mask,h,z,other).tape.take(k as int));
}

pub open spec fn copies<X>(rows:Law<X>,w:nat)->Law<X> {
    rows.map(|_:int,e:(X,nat)| (e.0,w*e.1))
}
pub open spec fn tickets<Z>(setup:Law<Z>,n:nat)->Law<(Z,Tape)> decreases setup.len() {
    if setup.len()==0 { Seq::empty() } else {
        let (z,w)=setup.last();
        tickets(setup.drop_last(),n) + copies(pushforward(fair(n),|raw:Tape| (z,raw)),w)
    }
}
proof fn append_sum<X>(a:Law<X>,b:Law<X>,f:spec_fn(X)->nat)
    ensures expectation(a+b,f)==expectation(a,f)+expectation(b,f)
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);} else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((a+b).last()==b.last());
        append_sum(a,b.drop_last(),f);
    }
}
proof fn scaled_sum<X>(rows:Law<X>,w:nat,f:spec_fn(X)->nat)
    ensures expectation(copies(rows,w),f)==w*expectation(rows,f)
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre=rows.drop_last(); let (x,q)=rows.last();
        assert(copies(rows,w).drop_last() =~= copies(pre,w));
        scaled_sum(pre,w,f);
        assert(copies(rows,w).len()==rows.len());
        assert(copies(rows,w).last()==(x,w*q));
        assert(expectation(copies(rows,w),f)==expectation(copies(pre,w),f)+(w*q)*f(x));
        assert(w*expectation(rows,f)==w*expectation(pre,f)+(w*q)*f(x)) by(nonlinear_arith)
            requires expectation(rows,f)==expectation(pre,f)+q*f(x);
    } else {assert(copies(rows,w).len()==0); assert(w*0nat==0) by(nonlinear_arith);}
}
// The inner law is fair conditional on the complete initial setup.
pub proof fn ticket_sum<Z>(setup:Law<Z>,n:nat,f:spec_fn((Z,Tape))->nat)
    ensures expectation(tickets(setup,n),f)==expectation(setup,|z:Z| expectation(fair(n),|b:Tape| f((z,b))))
    decreases setup.len(),
{
    if setup.len()>0 {
        let (z,w)=setup.last();
        let tag=|b:Tape| (z,b);
        let block=pushforward(fair(n),tag);
        assert(tickets(setup,n)==tickets(setup.drop_last(),n)+copies(block,w));
        let inner=|key:Z| expectation(fair(n),|b:Tape| f((key,b)));
        assert(inner(z)==expectation(fair(n),|b:Tape| f((z,b)))) by {
            assert((|b:Tape| f((z,b))) =~= (|b:Tape| f(tag(b))));
        }
        append_sum(tickets(setup.drop_last(),n),copies(block,w),f);
        scaled_sum(block,w,f);
        weighted_push(fair(n),|b:Tape| (z,b),f);
        ticket_sum(setup.drop_last(),n,f);
        assert(expectation(block,f)==inner(z));
        assert(expectation(setup,inner)==expectation(setup.drop_last(),inner)+w*inner(z));
    }
}

pub open spec fn trials<Z,S,C,P,U,A>(p:Sampling<Z,S,C>,obs:Observer<Z,P,U,A>,h:Horizon,setup:Law<Z>)
    ->Law<Trial<S,C,P,U,A>> {
    pushforward(tickets(setup,h.bits()),|v:(Z,Tape)| sample(p,obs,h,v.0,v.1))
}
pub open spec fn pairs<Z,S,R,C,T,P,U,A>(s:Sampling<Z,S,C>,r:Sampling<Z,R,T>,obs:Observer<Z,P,U,A>,
    mask:Policy<Z>,h:Horizon,setup:Law<Z>)->Law<Pair<S,R,C,T,P,U,A>> {
    pushforward(tickets(setup,h.bits()),|v:(Z,Tape)| coupled(s,r,obs,mask,h,v.0,v.1))
}
pub proof fn ticket_weight<Z>(setup:Law<Z>,n:nat)
    ensures weight(tickets(setup,n))==weight(setup)*weight(fair(n)),weight(fair(n))>0,
{
    let one=|_: (Z,Tape)| 1nat;
    let inner=|z:Z| expectation(fair(n),|b:Tape| one((z,b)));
    assert forall|z:Z| #[trigger] inner(z)==weight(fair(n)) by {
        finite_oracle::constant(fair(n),|b:Tape| one((z,b)),1);
    }
    finite_oracle::constant(setup,inner,weight(fair(n)));
    finite_oracle::constant(tickets(setup,n),one,1);
    ticket_sum(setup,n,one);fair_support(n);
}
pub proof fn marginals<Z,S,R,C,T,P,U,A>(s:Sampling<Z,S,C>,r:Sampling<Z,R,T>,obs:Observer<Z,P,U,A>,
    mask:Policy<Z>,h:Horizon,setup:Law<Z>)
    ensures ({
        let ps=pairs(s,r,obs,mask,h,setup);
        &&& identical_law(pushforward(ps,|p| ltrial(p)),trials(s,obs,h,setup))
        &&& identical_law(pushforward(ps,|p| rtrial(p)),trials(r,obs,h,setup))
    })
{
    let raw=tickets(setup,h.bits());
    let make=|v:(Z,Tape)| coupled(s,r,obs,mask,h,v.0,v.1);
    let ps=pairs(s,r,obs,mask,h,setup);
    let src=|v:(Z,Tape)| sample(s,obs,h,v.0,v.1);
    let game=|v:(Z,Tape)| sample(r,obs,h,v.0,v.1);
    let lp=|p:Pair<S,R,C,T,P,U,A>| ltrial(p);
    let rp=|p:Pair<S,R,C,T,P,U,A>| rtrial(p);
    assert forall|test:spec_fn(Trial<S,C,P,U,A>)->bool|
        #[trigger] passes(pushforward(ps,lp),test)==passes(trials(s,obs,h,setup),test) by {
        let f=|t:Trial<S,C,P,U,A>| if test(t) {1nat} else {0};
        let moved=|v:(Z,Tape)| f(lp(make(v)));
        let independent=|v:(Z,Tape)| f(src(v));
        weighted_push(ps,lp,f); weighted_push(raw,make,|p| f(lp(p))); weighted_push(raw,src,f);
        ticket_sum(setup,h.bits(),moved); ticket_sum(setup,h.bits(),independent);
        let a=|z:Z| expectation(fair(h.bits()),|b:Tape| moved((z,b)));
        let b=|z:Z| expectation(fair(h.bits()),|bits:Tape| independent((z,bits)));
        assert forall|z:Z| #[trigger] a(z)==b(z) by {
            let fixed=|bits:Tape| f(src((z,bits)));
            assert(fixed =~= (|bits:Tape| independent((z,bits))));
            let transformed=|bits:Tape| fixed(transform(mask(z),bits));
            assert forall|bits:Tape| #[trigger] moved((z,bits))==transformed(bits) by {
                columns(s,r,obs,mask,h,z,bits);
            }
            finite_oracle::agree(fair(h.bits()),|bits:Tape| moved((z,bits)),transformed);
            fair_transform(h.bits(),mask(z),fixed);
            assert(a(z)==expectation(fair(h.bits()),|bits:Tape| moved((z,bits))));
            assert(b(z)==expectation(fair(h.bits()),fixed));
        }
        finite_oracle::agree(setup,a,b);
        assert(expectation(raw,moved)==expectation(setup,a));
        assert(expectation(raw,independent)==expectation(setup,b));
        assert(moved =~= (|v:(Z,Tape)| (|p:Pair<S,R,C,T,P,U,A>| f(lp(p)))(make(v))));
    }
    assert forall|test:spec_fn(Trial<R,T,P,U,A>)->bool|
        #[trigger] passes(pushforward(ps,rp),test)==passes(trials(r,obs,h,setup),test) by {
        let f=|t:Trial<R,T,P,U,A>| if test(t) {1nat} else {0};
        let g=|v:(Z,Tape)| f(rp(make(v)));
        let other=|v:(Z,Tape)| f(game(v));
        weighted_push(ps,rp,f); weighted_push(raw,make,|p| f(rp(p))); weighted_push(raw,game,f);
        assert forall|v:(Z,Tape)| #[trigger] g(v)==other(v) by {columns(s,r,obs,mask,h,v.0,v.1);}
        finite_oracle::agree(raw,g,other);
        assert(g =~= (|v:(Z,Tape)| (|p:Pair<S,R,C,T,P,U,A>| f(rp(p)))(make(v))));
        assert(expectation(pushforward(ps,rp),f)==expectation(raw,g));
        assert(expectation(trials(r,obs,h,setup),f)==expectation(raw,other));
    }
}

proof fn observable<S,C,P,U,A>(w:World<S,C,P,U,A>,x:Law<Trial<S,C,P,U,A>>,y:Law<Trial<S,C,P,U,A>>)
    requires identical_law(x,y),
    ensures accepts(w,x)==accepts(w,y),
{
    let test=|t:Trial<S,C,P,U,A>| (t.test)(run(w,t.env,t.host,t.state,Seq::empty(),t.tape));
    let indicator=|t| if test(t) {1nat} else {0};
    assert(indicator =~= (|t| bit(w,t))); assert(passes(x,test)==passes(y,test));
}

pub proof fn sampled_application_bound<Z,S,R,C,T,M,U,A,D,B,Q,G,K,O,P>(
    deployed:World<S,C,P,U,A>,ideal:World<R,T,P,U,A>,prepare:Prepare<M,U,A,D,B,Q>,finish:Finish<B,O,M,P>,
    real_oracle:Oracle<G,Q,K,O>,dummy_oracle:Oracle<G,Q,K,O>,obs:Observer<Z,P,U,A>,
    source:Sampling<Z,S,C>,functionality:Sampling<Z,R,T>,game:Sampling<Z,(M,G),(D,K)>,
    left_mask:Policy<Z>,right_mask:Policy<Z>,setup:Law<Z>,h:Horizon,eps:nat)
    requires weight(setup)>0,
        ({
            let common=trials(game,obs,h,setup);
            let x=accepts(driver(prepare,finish,real_oracle),common);
            let y=accepts(driver(prepare,finish,dummy_oracle),common); let mass=weight(common);
            &&& guess(x,y,mass)<=guess(y,x,mass)+2*eps
            &&& guess(y,x,mass)<=guess(x,y,mass)+2*eps
        }),
    ensures ({
        let left=pairs(source,game,obs,left_mask,h,setup);
        let right=pairs(functionality,game,obs,right_mask,h,setup);
        let actual=trials(source,obs,h,setup); let sim=trials(functionality,obs,h,setup);
        let cost=loss(deployed,driver(prepare,finish,real_oracle),left)+eps
            +loss(ideal,driver(prepare,finish,dummy_oracle),right);
        let a=accepts(deployed,actual); let b=accepts(ideal,sim);
        &&& weight(actual)==weight(setup)*weight(fair(h.bits())) && weight(sim)==weight(actual) && weight(actual)>0
        &&& a<=b+cost && b<=a+cost
    })
{
    let left=pairs(source,game,obs,left_mask,h,setup);
    let right=pairs(functionality,game,obs,right_mask,h,setup);
    let common=trials(game,obs,h,setup); let raw=tickets(setup,h.bits());
    ticket_weight(setup,h.bits());
    weighted_push(raw,|v:(Z,Tape)| sample(game,obs,h,v.0,v.1),|_| 1nat);
    assert(weight(setup)*weight(fair(h.bits()))>0) by(nonlinear_arith)
        requires weight(setup)>0, weight(fair(h.bits()))>0;
    marginals(source,game,obs,left_mask,h,setup);
    marginals(functionality,game,obs,right_mask,h,setup);
    shared_bit::computational_environment_bound(deployed,ideal,prepare,finish,real_oracle,dummy_oracle,left,right,common,eps);
    observable(deployed,pushforward(left,|p| ltrial(p)),trials(source,obs,h,setup));
    observable(ideal,pushforward(right,|p| ltrial(p)),trials(functionality,obs,h,setup));
    shared_bit::equal_mass(pushforward(left,|p| ltrial(p)),trials(source,obs,h,setup));
    shared_bit::equal_mass(pushforward(right,|p| ltrial(p)),trials(functionality,obs,h,setup));
}
}
}
