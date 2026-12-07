//! Preserve a port certificate when the environment can stop after any joint observation.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address, application as a, bound, forward::PublicPort, joint as g,
    network_ideal as net, noise, offer_buffer as o, population as pop, port, queue_game as e,
    schedule as s, weighted, workers as w};

verus! {

pub open spec fn stopped(z: s::Schedule, stop: spec_fn(s::Trace) -> bool) -> s::Schedule {
    s::Schedule { env: |h: s::Trace| if stop(h) { None } else { (z.env)(h) }, ..z }
}

proof fn restrict_supply<P: PublicPort<Command=port::Command, Reply=port::Reply>, D: Hash>(
    l: a::State, x: net::State<P>, rules: o::Rules, z: s::Schedule,
    tape: Seq<()>, coins: Seq<net::Coin>, stop: spec_fn(s::Trace) -> bool,
)
    requires port::supply::<P,D>(l,x,rules,z,tape,coins),
    ensures port::supply::<P,D>(l,x,rules,stopped(z,stop),tape,coins),
    decreases tape.len(),
{
    if tape.len()>0 && coins.len()>0 && !stop(l.2.h) {
        if let Some((input, signal)) = a::env(z,l.0.len())(l.2.h) {
            let act = (z.host)(g::host_history(l.2.h),signal);
            let successor = a::world::<D>()(l,input,act,()).0;
            let ideal = net::world::<P,D>(l.1,port::generator::<P>(rules))(x,input,act,coins[0]).0;
            restrict_supply::<P,D>(successor,ideal,rules,z,tape.skip(1),coins.skip(1),stop);
        }
    }
}

pub proof fn certificate<N: noise::Primitives, P: PublicPort<Command=port::Command, Reply=port::Reply>, D: Hash>(
    ws: w::Workers, idx: Seq<Address>, q: e::State<()>, z: s::Schedule, n: nat,
    y: bound::Setup<P>, rules: o::Rules, safe: spec_fn(w::Rows) -> bool, stop: spec_fn(s::Trace) -> bool,
)
    requires weighted::supported::<N>(ws), weighted::certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe),
    ensures ({
        let short = stopped(z,stop);
        &&& weighted::certifies::<N,P,D>(ws,idx,q,short,n,y,rules,safe)
        &&& g::shared_bit::passes(pop::rows(ws),bound::missed::<N,P,D>(ws,idx,q,short,n,y,port::generator::<P>(rules)))
            <= g::shared_bit::passes(pop::rows(ws),|u:w::Rows| !safe(u))
    }),
{
    let law = pop::rows(ws);
    let short = stopped(z,stop);
    assert forall|i:int| 0<=i<law.len() && #[trigger] law[i].1>0 && safe(law[i].0)
        implies weighted::covered::<N,P,D>(ws,idx,q,short,n,y,rules)(law[i].0) by {
        let u = law[i].0;
        let t = a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
        let x = net::initial::<P>(q,(y.port)(u));
        restrict_supply::<P,D>(t.state,x,rules,z,t.tape,Seq::new(n,|j:int|(y.coins)(u,j as nat)),stop);
    }
    weighted::ceiling::<N,P,D>(ws,idx,q,short,n,y,rules,safe);
}
}
