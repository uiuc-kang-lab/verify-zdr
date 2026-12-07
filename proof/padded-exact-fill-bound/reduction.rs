//! Specialize the one-port application bound to a fixed-width client receipt gate.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,bound,forward::PublicPort,joint as g,network_ideal as net,
    noise,offer_buffer as o,order,population as pop,port,queue_game as e,schedule as s,traffic,two,weighted,workers as w};
use g::shared_bit as b;
verus! {
pub open spec fn early_setup<N:noise::Primitives>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>)->pop::External<a::State,()> {
    pop::External{state:|u:w::Rows|(w::views::<N>(ws,u,true),idx,s::initial(q)),coin:|_,_|()}
}
pub open spec fn early_path<N:noise::Primitives,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat)->spec_fn(w::Rows)->bool {
    |u:w::Rows|{let t=a::trial(w::views::<N>(ws,u,true),idx,q,z,n);order::first_early::<D>(t.state,z,t.tape).is_some()}
}
proof fn same_hist<S,C,D:Hash>(deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,p:a::Pair<S,C>,z:s::Schedule)
    requires p.env==a::env(z,p.right.0.len()),p.host==z.host,p.right.2.h.len()==0,p.right.2.c.len()==0,
    ensures !order::first_early::<D>(p.right,z,g::rtrial(p).tape).is_some() ==>
        g::cause(deployed,a::world::<D>(),p).is_some()==g::cause(deployed,order::world::<D>(),p).is_some(),
{
    assert(p.right.2.h =~= seq![]);
    order::schedule::<D>(p.right,z,g::rtrial(p).tape);
    let l=g::ltrial(p);let r=g::rtrial(p);
    g::exact_first(deployed,a::world::<D>(),p.env,p.host,p.left,p.right,seq![],l.tape,r.tape);
    g::exact_first(deployed,order::world::<D>(),p.env,p.host,p.left,p.right,seq![],l.tape,r.tape);
}
proof fn loss_step<S,C>(l:g::World<S,C,s::Public,g::Bytes,s::Action>,r:g::World<a::State,(),s::Public,g::Bytes,s::Action>,
    rows:a::Law<a::Pair<S,C>>,p:a::Pair<S,C>,weight:nat)
    ensures b::loss(l,r,rows.push((p,weight)))==b::loss(l,r,rows)+(if g::cause(l,r,p).is_some(){weight}else{0nat}),
{
    assert(rows.push((p,weight)).drop_last() =~= rows);
    match g::cause(l,r,p){Some(g::Difference::Public)=>{},Some(g::Difference::Private)=>{},None=>{}}
}
proof fn weights<N:noise::Primitives,D:Hash,S,C>(law:a::Law<w::Rows>,ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>)
    ensures ({
        let left=g::pushforward(law,pop::make::<N,S,C>(ws,idx,q,z,n,true,x));
        let same=g::pushforward(law,pop::make::<N,a::State,()>(ws,idx,q,z,n,true,early_setup::<N>(ws,idx,q)));
        let fee=b::passes(law,early_path::<N,D>(ws,idx,q,z,n));let early=order::world::<D>();let orig=a::world::<D>();
        &&& b::loss(early,orig,same)==fee
        &&& b::loss(deployed,orig,left)<=b::loss(deployed,early,left)+fee
    }),decreases law.len(),
{
    let mk=pop::make::<N,S,C>(ws,idx,q,z,n,true,x);let mk0=pop::make::<N,a::State,()>(ws,idx,q,z,n,true,early_setup::<N>(ws,idx,q));
    if law.len()>0 {
        let u=law.last().0;let t=a::trial(w::views::<N>(ws,u,true),idx,q,z,n);let p=mk(u);let own=mk0(u);
        pop::projection(t,x,u);pop::projection(t,early_setup::<N>(ws,idx,q),u);
        assert(g::ltrial(own).tape =~= t.tape);assert(t.state.2.h =~= seq![]);
        order::schedule::<D>(t.state,z,t.tape);
        assert(g::cause(order::world::<D>(),a::world::<D>(),own).is_some()==early_path::<N,D>(ws,idx,q,z,n)(u));
        same_hist::<S,C,D>(deployed,p,z);
        weights::<N,D,S,C>(law.drop_last(),ws,idx,q,z,n,deployed,x);
        let weight=law.last().1;let early=order::world::<D>();let orig=a::world::<D>();
        let left=g::pushforward(law.drop_last(),mk);let right=g::pushforward(law.drop_last(),mk0);
        loss_step(deployed,orig,left,p,weight);loss_step(deployed,early,left,p,weight);
        loss_step(early,orig,right,own,weight);
        let hit=early_path::<N,D>(ws,idx,q,z,n);
        assert(b::passes(law,hit)==b::passes(law.drop_last(),hit)+(if hit(u){weight}else{0nat}));
        assert(g::pushforward(law,mk)==left.push((p,weight)));
        assert(g::pushforward(law,mk0)==right.push((own,weight)));
        assert(g::pushforward(law,mk).drop_last() =~= g::pushforward(law.drop_last(),mk));
        assert(g::pushforward(law,mk0).drop_last() =~= g::pushforward(law.drop_last(),mk0));
    }
}
pub proof fn application<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(
    y:bound::Setup<P>,rules:o::Rules,sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,safe:spec_fn(w::Rows)->bool)
    requires ({
        let ws=s::roster::<D>(sources,idx,q,z,n);
        &&& weighted::supported::<N>(ws) && roster::support::mass(ws)>0 && weighted::certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe)
    }),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let law=pop::rows(ws);let x=early_setup::<N>(ws,idx,q);
        let actual=pop::source(ws,z,n,x);let ideal=pop::source(ws,z,n,bound::exterior(q,y));
        let fee=b::passes(law,early_path::<N,D>(ws,idx,q,z,n));let rest=b::passes(law,|u:w::Rows|!safe(u));
        &&& b::loss(order::world::<D>(),a::world::<D>(),pop::pairs::<N,a::State,()>(ws,idx,q,z,n,true,x))==fee
        &&& traffic::dist(k*b::accepts(order::world::<D>(),actual),k*b::accepts(net::world::<P,D>(idx,port::generator::<P>(rules)),ideal))
              <=w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*(fee+rest)
    }),
{
    let ws=s::roster::<D>(sources,idx,q,z,n);let x=early_setup::<N>(ws,idx,q);let y0=bound::exterior(q,y);
    weights::<N,D,a::State,()>(pop::rows(ws),ws,idx,q,z,n,order::world::<D>(),x);
    weighted::application::<N,P,D,a::State,()>(order::world::<D>(),pop::source(ws,z,n,x),pop::source(ws,z,n,y0),x,y,rules,sources,idx,q,z,n,safe);
}
pub proof fn deployment<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>,y:bound::Setup<P>,rules:o::Rules,
    sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,safe:spec_fn(w::Rows)->bool)
    requires ({
        let ws=s::roster::<D>(sources,idx,q,z,n);
        &&& weighted::supported::<N>(ws) && roster::support::mass(ws)>0 && weighted::certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe)
    }),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let law=pop::rows(ws);
        let left=pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x);let target=net::world::<P,D>(idx,port::generator::<P>(rules));
        let residual=b::loss(deployed,order::world::<D>(),left);
        let fee=b::passes(law,early_path::<N,D>(ws,idx,q,z,n));let rest=b::passes(law,|u:w::Rows|!safe(u));
        &&& b::loss(deployed,a::world::<D>(),left)<=residual+fee
        &&& traffic::dist(k*b::accepts(deployed,pop::source(ws,z,n,x)),k*b::accepts(target,pop::source(ws,z,n,bound::exterior(q,y))))
              <=w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*(residual+fee+rest)
    }),
{
    hide(b::loss);hide(b::passes);hide(b::accepts);hide(traffic::dist);hide(w::cost);hide(s::roster);hide(pop::rows);
    let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let law=pop::rows(ws);
    let left=pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x);let base=b::loss(deployed,a::world::<D>(),left);
    let residual=b::loss(deployed,order::world::<D>(),left);let fee=b::passes(law,early_path::<N,D>(ws,idx,q,z,n));
    let rest=b::passes(law,|u:w::Rows|!safe(u));
    weights::<N,D,S,C>(law,ws,idx,q,z,n,deployed,x);
    weighted::application::<N,P,D,S,C>(deployed,pop::source(ws,z,n,x),pop::source(ws,z,n,bound::exterior(q,y)),x,y,rules,sources,idx,q,z,n,safe);
    assert(k*(base+rest)<=k*(residual+fee+rest)) by(nonlinear_arith) requires base<=residual+fee;
}
}
