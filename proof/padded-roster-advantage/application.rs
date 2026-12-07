//! Apply per-worker primitive ceilings to the two confirmed exterior trials.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,confirmation as model,confirmed_bound as bound,forward::PublicPort,
    joint as g,joint_law as law,network_ideal as net,noise,population as pop,prices,queue_game as e,
    retry,schedule as s,traffic,two,workers as w};
use g::shared_bit as b;
verus! {

proof fn substitute(k:nat,d:nat,one:nat,other:nat,c:nat,m:nat,r:nat,f:nat,h:nat,cap:nat)
    requires k>0,traffic::dist(k*one,k*other)<=c*(h+k*r)+k*f, d*h<=k*m*cap,
    ensures d*traffic::dist(one,other)<=c*m*cap+d*(c*r+f),
{
    if one>=other {
        assert(k*one>=k*other && k*one-k*other==k*(one-other)) by(nonlinear_arith) requires one>=other;
    } else {
        assert(k*other>=k*one && k*other-k*one==k*(other-one)) by(nonlinear_arith) requires other>one;
    }
    let delta=traffic::dist(one,other);
    assert(k*delta==traffic::dist(k*one,k*other));
    assert(k*(d*delta)<=k*(c*m*cap+d*(c*r+f))) by(nonlinear_arith)
        requires k*delta<=c*(h+k*r)+k*f,d*h<=k*m*cap;
    assert(d*delta<=c*m*cap+d*(c*r+f)) by(nonlinear_arith)
        requires k>0,k*(d*delta)<=k*(c*m*cap+d*(c*r+f));
}

pub proof fn application<N:noise::Primitives,P:PublicPort,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>,y:bound::Setup<P>,
    gen:net::Generator<P>,ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,plan:law::Plans,
    real_stop:spec_fn(retry::Tape)->pop::Outside<S,C>,ideal_stop:spec_fn(retry::Tape)->pop::Outside<net::State<P>,net::Coin>,
    denominator:nat,caps:Seq<nat>)
    requires law::admissible(ws,plan),w::good::<N>(ws),roster::support::mass(ws)>0,
        denominator>0,two::scale()>0,prices::priced::<N>(ws,bound::tester::<D>(idx,q,z,n),denominator,caps),
    ensures ({
        let target=model::world::<P,D>(idx,gen);
        let one=retry::accepted(deployed,ws,plan,z,n,x,real_stop);
        let other=retry::accepted(target,ws,plan,z,n,bound::exterior(q,y),ideal_stop);
        let r=b::loss(deployed,model::source_world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
        let q0=b::passes(pop::rows(ws),bound::missed::<N,P,D>(ws,idx,q,z,n,y,gen));
        let f=retry::tally(ws,plan,retry::stops(retry::disagree(retry::failure_vote(deployed,real_stop),
            retry::failure_vote(target,ideal_stop))));
        let copies=law::scale(ws,plan);let m=roster::support::mass(ws);
        &&& denominator*traffic::dist(one,other)<=copies*m*prices::total(caps)+denominator*(copies*(r+q0)+f)
        &&& law::all(ws,plan)==copies*m+law::failed(ws,plan) && f<=law::failed(ws,plan)
    }),
{
    hide(w::cost);hide(b::loss);hide(b::passes);hide(traffic::dist);hide(bound::tester);
    let target=model::world::<P,D>(idx,gen);let test=bound::tester::<D>(idx,q,z,n);
    retry::application::<N,P,D,S,C>(deployed,x,y,gen,ws,idx,q,z,n,plan,real_stop,ideal_stop);
    prices::bound::<N>(ws,test,denominator,caps);
    substitute(two::scale(),denominator,retry::accepted(deployed,ws,plan,z,n,x,real_stop),
        retry::accepted(target,ws,plan,z,n,bound::exterior(q,y),ideal_stop),law::scale(ws,plan),roster::support::mass(ws),
        b::loss(deployed,model::source_world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x))+
            b::passes(pop::rows(ws),bound::missed::<N,P,D>(ws,idx,q,z,n,y,gen)),
        retry::tally(ws,plan,retry::stops(retry::disagree(retry::failure_vote(deployed,real_stop),
            retry::failure_vote(target,ideal_stop)))),w::cost::<N>(ws,test),prices::total(caps));
}
}
