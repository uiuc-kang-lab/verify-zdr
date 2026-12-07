//! Application bound charged only for the total weight outside certified port-supply rows.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,bound,dispatch,forward::PublicPort,joint as g,
    network_ideal as net,noise,offer_buffer as o,population as pop,port,queue_game as e,rows,schedule as s,traffic,two,workers as w};
use g::shared_bit as b;
verus! {
pub open spec fn covered<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(ws:w::Workers,
    idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,y:bound::Setup<P>,rules:o::Rules)->spec_fn(w::Rows)->bool{
    |u:w::Rows|{
        let t=a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
        port::supply::<P,D>(t.state,net::initial::<P>(q,(y.port)(u)),rules,z,t.tape,Seq::new(n,|j:int|(y.coins)(u,j as nat)))
    }
}
pub proof fn supplied<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(ws:w::Workers,
    idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,y:bound::Setup<P>,rules:o::Rules,u:w::Rows)
    requires rows::in_range(ws,u),forall|i:int|0<=i<ws.len() ==> roster::support::supported::<N>(#[trigger] ws[i]),
        covered::<N,P,D>(ws,idx,q,z,n,y,rules)(u),
    ensures bound::witness::<N,P,D>(ws,idx,q,z,n,y,port::generator::<P>(rules),u).is_none(),
{
    let v=w::views::<N>(ws,u,false);let t=a::trial(v,idx,q,z,n);let x=net::initial::<P>(q,(y.port)(u));
    let tape=Seq::new(n,|j:int|(y.coins)(u,j as nat));
    rows::views::<N>(ws,u,false);dispatch::initial::<P>(v,idx,q,(y.port)(u));
    port::histories::<P,D>(t.state,x,rules,z,t.tape,tape);
    net::first::<P,D>(t.state,x,port::generator::<P>(rules),z,t.tape,tape);
}
proof fn total<U>(law:a::Law<U>,hit:spec_fn(U)->bool,safe:spec_fn(U)->bool)
    requires forall|i:int|0<=i<law.len() && #[trigger] law[i].1>0 ==> !(hit(law[i].0) && safe(law[i].0)),
    ensures b::passes(law,hit)<=b::passes(law,|u:U|!safe(u)),
        b::passes(law,safe)+b::passes(law,|u:U|!safe(u))==b::passes(law,|_:U|true),
    decreases law.len(),
{
    if law.len()>0 {
        let prev=law.drop_last();
        assert forall|i:int|0<=i<prev.len() && #[trigger] prev[i].1>0 implies !(hit(prev[i].0) && safe(prev[i].0))
            by{assert(prev[i]==law[i]);}
        total(prev,hit,safe);assert(law.last()==law[law.len()-1]);
    }
}
pub open spec fn supported<N:noise::Primitives>(ws:w::Workers)->bool {
    forall|i:int|0<=i<ws.len() ==> roster::support::supported::<N>(#[trigger] ws[i])
}
pub open spec fn certifies<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(ws:w::Workers,
    idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,y:bound::Setup<P>,rules:o::Rules,safe:spec_fn(w::Rows)->bool)->bool{
    let law=pop::rows(ws);
    forall|i:int|0<=i<law.len() && #[trigger] law[i].1>0 && safe(law[i].0) ==>
        covered::<N,P,D>(ws,idx,q,z,n,y,rules)(law[i].0)
}
pub proof fn ceiling<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(ws:w::Workers,
    idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,y:bound::Setup<P>,rules:o::Rules,safe:spec_fn(w::Rows)->bool)
    requires supported::<N>(ws),certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe),
    ensures ({
        let law=pop::rows(ws);let missed=bound::missed::<N,P,D>(ws,idx,q,z,n,y,port::generator::<P>(rules));
        &&& b::passes(law,missed)<=b::passes(law,|u:w::Rows|!safe(u))
        &&& b::passes(law,safe)+b::passes(law,|u:w::Rows|!safe(u))==b::passes(law,|_|true)
    }),
{
    let law=pop::rows(ws);let hit=bound::missed::<N,P,D>(ws,idx,q,z,n,y,port::generator::<P>(rules));
    assert forall|i:int|0<=i<law.len() && #[trigger] law[i].1>0 implies !(hit(law[i].0) && safe(law[i].0)) by{
        if safe(law[i].0){rows::enumerated(ws,i);supplied::<N,P,D>(ws,idx,q,z,n,y,rules,law[i].0);}
    }
    total(law,hit,safe);
}
pub proof fn supply_mass<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(ws:w::Workers,
    idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,y:bound::Setup<P>,rules:o::Rules)
    requires supported::<N>(ws),
    ensures ({
        let law=pop::rows(ws);let supply=covered::<N,P,D>(ws,idx,q,z,n,y,rules);
        let hit=bound::missed::<N,P,D>(ws,idx,q,z,n,y,port::generator::<P>(rules));
        &&& b::passes(law,hit)+b::passes(law,supply)<=b::passes(law,|_|true)
        &&& b::passes(law,supply)==b::passes(law,|_|true) ==> b::passes(law,hit)==0
    }),
{ceiling::<N,P,D>(ws,idx,q,z,n,y,rules,covered::<N,P,D>(ws,idx,q,z,n,y,rules));}
proof fn row_mass(law:a::Law<w::Rows>)
    ensures b::passes(law,|_|true)==pop::weighted(law,|_|1nat),decreases law.len(),
{if law.len()>0 {row_mass(law.drop_last());}}
pub proof fn application<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,real_trials:a::Law<pop::Outside<S,C>>,
    ideal:a::Law<pop::Outside<net::State<P>,net::Coin>>,x:pop::External<S,C>,y:bound::Setup<P>,rules:o::Rules,
    sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,safe:spec_fn(w::Rows)->bool)
    requires ({
        let ws=s::roster::<D>(sources,idx,q,z,n);
        &&& supported::<N>(ws) && roster::support::mass(ws)>0 && certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe)
        &&& b::identical_law(real_trials,pop::source(ws,z,n,x))
        &&& b::identical_law(ideal,pop::source(ws,z,n,bound::exterior(q,y)))
    }),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let target=net::world::<P,D>(idx,port::generator::<P>(rules));
        let left=pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x);let law=pop::rows(ws);
        let remaining=b::passes(law,|u:w::Rows|!safe(u));let mass=roster::support::mass(ws);
        &&& b::passes(real_trials,|_|true)==mass && b::passes(ideal,|_|true)==mass && b::passes(law,safe)+remaining==mass
        &&& traffic::dist(k*b::accepts(deployed,real_trials),k*b::accepts(target,ideal))<=
            w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*(b::loss(deployed,a::world::<D>(),left)+remaining)
    }),
{
    hide(b::passes);hide(b::loss);hide(b::accepts);hide(g::pushforward);hide(pop::rows);hide(s::roster);
    hide(w::cost);hide(a::world);hide(net::world);hide(traffic::dist);hide(port::generator);
    let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let law=pop::rows(ws);let gen=port::generator::<P>(rules);
    let l=b::loss(deployed,a::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
    let missed=b::passes(law,bound::missed::<N,P,D>(ws,idx,q,z,n,y,gen));let rest=b::passes(law,|u:w::Rows|!safe(u));
    roster::support::roster::<N>(ws);bound::application::<N,P,D,S,C>(deployed,real_trials,ideal,x,y,gen,sources,idx,q,z,n);
    ceiling::<N,P,D>(ws,idx,q,z,n,y,rules,safe);
    assert(k*(l+missed)<=k*(l+rest)) by(nonlinear_arith) requires missed<=rest;
    row_mass(law);pop::integrate(ws,|_:w::Rows|1nat);
    roster::support::normalization(ws);
}
}
