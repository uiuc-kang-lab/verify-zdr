//! The actual bounded-retry application with clean reached-exhaustion constructors.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{actors as a,addressed::Address,exhaustion as e,failed as f,forward::PublicPort,joint as g,
    joint_law as law,mixed as m,mixed_application as app,network_ideal as net,noise,offer_buffer as offer,
    population as pop,prices,queue_game as queue,stops,timed as t,traffic,two,wire_port as wire,workers as w};
verus! {
pub open spec fn charged(ws:w::Workers,plan:law::Plans,left:spec_fn(stops::Tape)->bool,right:spec_fn(stops::Tape)->bool)->nat {
    stops::tally(ws,plan,|_:bool,t:stops::Tape|if f::failure(e::scan(ws,t,0)).is_some() && left(t)!=right(t){1nat}else{0nat})
}
pub proof fn application<N:noise::Primitives,D:Hash,P:PublicPort<Command=wire::Command,Reply=wire::Reply>,S,K,B,BR,BI,C,CI>(
    deployed:app::World<(S,a::System<BR>),K>,c:a::Config,p:m::Program,z:a::Observer,ports:a::Ports<B,C>,start:B,tape:Seq<C>,
    idx:Seq<Address>,q:queue::State<()>,x:t::Outside<(S,a::System<BR>),K>,y:t::Outside<(net::State<P>,a::System<BI>),(net::Coin,CI)>,
    sim:a::Ports<BI,CI>,rules:offer::Rules,plan:law::Plans,real_base:S,ideal_port:P::State,
    after_real:f::Continuation<BR,K>,after_ideal:f::Continuation<BI,(net::Coin,CI)>,d:nat,caps:Seq<nat>)
    requires a::registered(c,p,idx),forall|u:w::Rows|#[trigger] (y.state)(u).1.1==a::initial(c),d>0,two::scale()>0,{
        let ws=m::honest(c.parties,p);let test=t::tester::<D,_,_,_,_>(idx,q,a::protocol(c,z),a::policy(c,ports),(start,a::initial(c)),tape);
        &&& w::good::<N>(ws) && law::admissible(ws,plan) && prices::priced::<N>(ws,test,d,caps)
    },
    ensures ({
        let ws=m::honest(c.parties,p);let protocol=a::protocol(c,z);let initial=(start,a::initial(c));
        let src=t::source::<D,_,_,_,_>(a::policy(c,ports));
        let target=t::target::<P,D,_,_,_,_>(idx,rules,a::policy(c,sim));
        let lr=f::producer(real_base,c,ws,after_real);let rr=f::producer(net::initial::<P>(q,ideal_port),c,ws,after_ideal);
        let left=app::failure(deployed,protocol,ws.len(),lr);let right=app::failure(target,protocol,ws.len(),rr);
        let l=|u:w::Rows|t::pair::<N,_,_,_,_,_,_>(ws,idx,q,protocol,initial,tape,true,x,u);
        let r=|u:w::Rows|t::pair::<N,_,_,_,_,_,_>(ws,idx,q,protocol,initial,tape,false,y,u);
        let loss=t::charges(deployed,src,g::pushforward(pop::rows(ws),l))+t::charges(target,src,g::pushforward(pop::rows(ws),r));
        let fail=charged(ws,plan,left,right);let copies=law::scale(ws,plan);let mass=roster::support::mass(ws);
        &&& caps.len()==p.len() && law::all(ws,plan)==copies*mass+law::failed(ws,plan) && fail<=law::failed(ws,plan)
        &&& d*traffic::dist(app::accepted(deployed,ws,plan,l,left),app::accepted(target,ws,plan,r,right))
            <=copies*mass*prices::total(caps)+d*(copies*loss+fail)
        &&& forall|t:stops::Tape,u:stops::Tape|#[trigger] e::agrees(ws,t,u,0) ==> lr(t)==lr(u) && rr(t)==rr(u)
            && left(t)==left(u) && right(t)==right(u) && lr(t).0.1.1==a::initial(c) && rr(t).0.1.1==a::initial(c)
    }),
{
    let ws=m::honest(c.parties,p);let protocol=a::protocol(c,z);
    let ib=net::initial::<P>(q,ideal_port);let target=t::target::<P,D,_,_,_,_>(idx,rules,a::policy(c,sim));
    let lr=f::producer(real_base,c,ws,after_real);let rr=f::producer(ib,c,ws,after_ideal);
    app::application::<N,D,P,_,_,_,_,_,_>(deployed,c,p,z,ports,start,tape,idx,q,x,y,sim,rules,plan,lr,rr,d,caps);
    let left=app::failure(deployed,protocol,ws.len(),lr);let right=app::failure(target,protocol,ws.len(),rr);
    let diff=stops::disagree(left,right);f::gates(ws,plan,diff);
    assert((|_:bool,t:stops::Tape|if f::failure(e::scan(ws,t,0)).is_some() && diff(t){1nat}else{0nat}) =~=
           (|_:bool,t:stops::Tape|if f::failure(e::scan(ws,t,0)).is_some() && left(t)!=right(t){1nat}else{0nat}));
    assert forall|t:stops::Tape,u:stops::Tape|#[trigger] e::agrees(ws,t,u,0) implies lr(t)==lr(u) && rr(t)==rr(u)
        && left(t)==left(u) && right(t)==right(u) && lr(t).0.1.1==a::initial(c) && rr(t).0.1.1==a::initial(c) by{
        f::stopped(real_base,c,ws,after_real,deployed,z,t,u);f::stopped(ib,c,ws,after_ideal,target,z,t,u);
    }
}
// A release that ends at startup exhaustion contributes no failed-tape
// disagreement when both experiments run the same empty stopped history.
pub proof fn quiet<S,R,B,T,K,L>(c:a::Config,ws:w::Workers,plan:law::Plans,z:a::Observer,one:app::World<(S,a::System<B>),K>,
    two:app::World<(R,a::System<T>),L>,src:S,dst:R,b:B,t:T)
    requires law::admissible(ws,plan),
    ensures charged(ws,plan,app::failure(one,a::protocol(c,z),ws.len(),f::producer(src,c,ws,f::halt(b))),
        app::failure(two,a::protocol(c,z),ws.len(),f::producer(dst,c,ws,f::halt(t))))==0,
{
    let left=app::failure(one,a::protocol(c,z),ws.len(),f::producer(src,c,ws,f::halt(b)));
    let right=app::failure(two,a::protocol(c,z),ws.len(),f::producer(dst,c,ws,f::halt(t)));
    let actual=|_:bool,u:stops::Tape|if f::failure(e::scan(ws,u,0)).is_some() && left(u)!=right(u){1nat}else{0nat};
    let zero=|_:bool,_:stops::Tape|0nat;
    assert(actual =~= zero) by{
        assert forall|ok:bool,u:stops::Tape|#[trigger] actual(ok,u)==zero(ok,u) by{
            f::immediate(src,c,ws,b,one,z,u);f::immediate(dst,c,ws,t,two,z,u);
        }
    }
    stops::population(ws,plan,zero,0,0);
    assert(law::product(ws,plan,|_:w::Rows|1nat)*0+law::failed(ws,plan)*0==0) by(nonlinear_arith);
}
}
