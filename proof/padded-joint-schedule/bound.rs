//! Computational comparison using the concrete full-action ideal and its first differing read.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,forward::PublicPort,joint as g,network_ideal as net,
    noise,population as pop,queue_game as e,schedule as s,traffic,two,workers as w};
use g::shared_bit as b;
verus! {
pub struct Setup<P:PublicPort>{pub port:spec_fn(w::Rows)->P::State,pub coins:spec_fn(w::Rows,nat)->net::Coin}
pub open spec fn exterior<P:PublicPort>(q:e::State<()>,y:Setup<P>)->pop::External<net::State<P>,net::Coin>{
    pop::External{state:|u:w::Rows|net::initial::<P>(q,(y.port)(u)),coin:y.coins}
}
pub open spec fn witness<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,
    q:e::State<()>,z:s::Schedule,n:nat,y:Setup<P>,gen:net::Generator<P>,u:w::Rows)->Option<net::Witness>{
    let t=a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
    net::mismatch::<P,D>(t.state,net::initial::<P>(q,(y.port)(u)),gen,z,t.tape,Seq::new(n,|j:int|(y.coins)(u,j as nat)))
}
proof fn symmetric<S,R,C,T,P,U,A>(l:g::World<S,C,P,U,A>,r:g::World<R,T,P,U,A>,env:g::Env<P,U>,host:g::Host<P,A>,
    x:S,y:R,h:g::History<P>,t:Seq<C>,u:Seq<T>)
    requires t.len()==u.len(),
    ensures g::first(l,r,env,host,x,y,h,t,u)==g::first(r,l,env,host,y,x,h,u,t),
    decreases t.len(),
{
    if t.len()>0 {if let Some(cmd)=env(h){
        let (nx,lrow)=g::advance(l,host,x,h,cmd,t[0]);let(ny,rrow)=g::advance(r,host,y,h,cmd,u[0]);
        if lrow.public==rrow.public && lrow.private==rrow.private {
            assert(lrow==rrow);symmetric(l,r,env,host,nx,ny,h.push(lrow),t.skip(1),u.skip(1));
        }
    }}
}
pub proof fn cause<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,y:Setup<P>,gen:net::Generator<P>,u:w::Rows)
    ensures ({
        let pair=pop::make::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,exterior(q,y))(u);
        let m=witness::<N,P,D>(ws,idx,q,z,n,y,gen,u);
        &&& g::cause(net::world::<P,D>(idx,gen),a::world::<D>(),pair)==if m.is_some(){Some(g::Difference::Public)}else{None}
        &&& m.is_some() ==> m.unwrap().position<n && m.unwrap().source!=m.unwrap().simulated
    }),
{
    let v=w::views::<N>(ws,u,false);let t=a::trial(v,idx,q,z,n);
    let x=exterior(q,y);let pair=pop::pair(t,x,u);
    pop::projection(t,x,u);
    let right=g::rtrial(pair);let left=g::ltrial(pair);
    assert(left.tape =~= Seq::new(n,|j:int|(y.coins)(u,j as nat)));
    assert(right==t);
    assert(left.state==net::initial::<P>(q,(y.port)(u)));
    assert(pair==pop::make::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,x)(u));
    net::common_start::<P>(v,idx,q,(y.port)(u));
    net::first::<P,D>(t.state,left.state,gen,z,right.tape,left.tape);
    symmetric(a::world::<D>(),net::world::<P,D>(idx,gen),t.env,t.host,t.state,left.state,seq![],right.tape,left.tape);
    let difference=g::cause(net::world::<P,D>(idx,gen),a::world::<D>(),pair);
    assert(difference==g::first(a::world::<D>(),net::world::<P,D>(idx,gen),t.env,t.host,t.state,left.state,seq![],right.tape,left.tape));
    let m=witness::<N,P,D>(ws,idx,q,z,n,y,gen,u);
    assert(m==net::mismatch::<P,D>(t.state,left.state,gen,z,right.tape,left.tape));
    assert(difference!=Some(g::Difference::Private));
    assert((difference==Some(g::Difference::Public))==m.is_some());
    match difference {Some(g::Difference::Public)=>{},Some(g::Difference::Private)=>{},None=>{}}
    assert(difference==(if m.is_some(){Some(g::Difference::Public)}else{None}));
    if let Some(w)=m {assert(w.position<n && w.source!=w.simulated);}

}
pub open spec fn missed<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,q:e::State<()>,
    z:s::Schedule,n:nat,y:Setup<P>,gen:net::Generator<P>)->spec_fn(w::Rows)->bool{
    |u:w::Rows|witness::<N,P,D>(ws,idx,q,z,n,y,gen,u).is_some()
}
pub open spec fn missing_query()->crate::routing::Read {crate::routing::Read{address:0,budget:1}}
pub open spec fn missing_schedule()->s::Schedule {
    s::Schedule{env:|_:s::Trace|Some(((),seq![])),host:|_,_|s::Action::Read(missing_query()),test:|_|true}
}
pub open spec fn zero_generator<P:PublicPort>()->net::Generator<P> {
    net::Generator::<P>{ask:|_,_,_|None,finish:|_,_,_,_|(seq![],crate::routing::Answer::ZeroBudget)}
}
pub proof fn missing_worker<N:noise::Primitives,P:PublicPort,D:Hash>(idx:Seq<Address>,q:e::State<()>,y:Setup<P>)
    ensures b::passes(pop::rows(seq![]),missed::<N,P,D>(seq![],idx,q,missing_schedule(),1,y,zero_generator::<P>()))==1,
{
    let query=missing_query();let z=missing_schedule();let gen=zero_generator::<P>();
    let ws:w::Workers=seq![];let u:w::Rows=seq![];let v=w::views::<N>(ws,u,false);assert(v.len()==0);
    let t=a::trial(v,idx,q,z,1);let right=net::initial::<P>(q,(y.port)(u));let coin=(y.coins)(u,0);
    let sim=net::world::<P,D>(idx,gen)(right,seq![],s::Action::Read(query),coin);
    let prior=a::world::<D>()(t.state,seq![],s::Action::Read(query),());
    assert(sim.1==s::Public::Read(query,crate::routing::Answer::ZeroBudget));
    assert(prior.1==s::Public::Read(query,crate::routing::Answer::MissingWorker));
    assert(witness::<N,P,D>(ws,idx,q,z,1,y,gen,u).is_some());
    assert(pop::rows(ws) =~= seq![(u,1nat)]);
    let rows=pop::rows(ws);let f=missed::<N,P,D>(ws,idx,q,z,1,y,gen);
    assert(f(u));assert(rows.last()==(u,1nat));assert(rows.drop_last().len()==0);
    assert(b::passes(rows.drop_last(),f)==0);
    assert(b::passes(rows,f)==b::passes(rows.drop_last(),f)+rows.last().1*(if f(rows.last().0){1nat}else{0nat}));
}
proof fn reduce<N:noise::Primitives,P:PublicPort,D:Hash>(l:a::Law<w::Rows>,ws:w::Workers,idx:Seq<Address>,q:e::State<()>,
    z:s::Schedule,n:nat,y:Setup<P>,gen:net::Generator<P>)
    ensures b::loss(net::world::<P,D>(idx,gen),a::world::<D>(),g::pushforward(l,
        pop::make::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,exterior(q,y))))==
            b::passes(l,missed::<N,P,D>(ws,idx,q,z,n,y,gen)),
    decreases l.len(),
{
    if l.len()>0 {
        let prev=l.drop_last();let mk=pop::make::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,exterior(q,y));
        reduce::<N,P,D>(prev,ws,idx,q,z,n,y,gen);
        cause::<N,P,D>(ws,idx,q,z,n,y,gen,l.last().0);
        assert(g::pushforward(l,mk).drop_last() =~= g::pushforward(prev,mk));
    }
}
proof fn triangle(k:nat,src:nat,one:nat,two:nat,dst:nat,l:nat,r:nat,charge:nat)
    requires src<=one+l,one<=src+l,dst<=two+r,two<=dst+r,traffic::dist(k*two,k*one)<=charge,
    ensures traffic::dist(k*src,k*dst)<=charge+k*(l+r),
{
    assert(k*src<=k*one+k*l && k*one<=k*src+k*l && k*dst<=k*two+k*r && k*two<=k*dst+k*r)
        by(nonlinear_arith) requires src<=one+l,one<=src+l,dst<=two+r,two<=dst+r;
    assert(k*(l+r)==k*l+k*r) by(nonlinear_arith);
}
proof fn side<N:noise::Primitives,D:Hash,S,C>(outside:g::World<S,C,s::Public,g::Bytes,s::Action>,
    law:a::Law<pop::Outside<S,C>>,ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,bit:bool,x:pop::External<S,C>)
    requires b::identical_law(law,pop::source(ws,z,n,x)),
    ensures ({
        let sum=b::accepts(outside,law);let mid=w::endpoint::<N>(ws,s::tester::<D>(idx,q,z,n),bit);
        let loss=b::loss(outside,a::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,bit,x));
        &&& sum<=mid+loss && mid<=sum+loss && b::passes(law,|_|true)==roster::support::mass(ws)
    }),
{
    let pairs=pop::pairs::<N,S,C>(ws,idx,q,z,n,bit,x);
    pop::right_law::<N,S,C>(ws,idx,q,z,n,bit,x);pop::left_law::<N,S,C>(ws,idx,q,z,n,bit,x);
    assert(b::identical_law(law,g::pushforward(pairs,|p|g::ltrial(p))));
    a::exterior::<N,D,S,C>(outside,law,pairs,ws,idx,q,z,n,bit);
}
pub proof fn application<N:noise::Primitives,P:PublicPort,D:Hash,S,C>(deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,
    real_trials:a::Law<pop::Outside<S,C>>,ideal:a::Law<pop::Outside<net::State<P>,net::Coin>>,
    x:pop::External<S,C>,y:Setup<P>,gen:net::Generator<P>,sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat)
    requires ({
        let ws=s::roster::<D>(sources,idx,q,z,n);
        &&& w::good::<N>(ws) && roster::support::mass(ws)>0
        &&& b::identical_law(real_trials,pop::source(ws,z,n,x))
        &&& b::identical_law(ideal,pop::source(ws,z,n,exterior(q,y)))
    }),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let target=net::world::<P,D>(idx,gen);
        let left=pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x);
        let discrepancy=b::loss(deployed,a::world::<D>(),left)+b::passes(pop::rows(ws),missed::<N,P,D>(ws,idx,q,z,n,y,gen));
        &&& traffic::dist(k*b::accepts(deployed,real_trials),k*b::accepts(target,ideal))<=
            w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*discrepancy
        &&& b::passes(real_trials,|_|true)==roster::support::mass(ws) && b::passes(ideal,|_|true)==roster::support::mass(ws)
    }),
{
    hide(b::accepts);hide(b::passes);hide(b::loss);hide(a::world);hide(net::world);
    hide(s::roster);hide(w::endpoint);hide(w::cost);hide(s::tester);hide(pop::rows);hide(pop::source);
    hide(pop::make);hide(g::pushforward);hide(exterior);hide(roster::support::mass);hide(w::good);
    hide(traffic::dist);hide(missed);
    let ws=s::roster::<D>(sources,idx,q,z,n);let target=net::world::<P,D>(idx,gen);let ext=exterior(q,y);
    let left=pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x);let right=pop::pairs::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,ext);
    side::<N,D,S,C>(deployed,real_trials,ws,idx,q,z,n,true,x);
    side::<N,D,net::State<P>,net::Coin>(target,ideal,ws,idx,q,z,n,false,ext);
    w::comparison::<N>(ws,s::tester::<D>(idx,q,z,n));
    let src=b::accepts(deployed,real_trials);let dst=b::accepts(target,ideal);let t=s::tester::<D>(idx,q,z,n);
    let one=w::endpoint::<N>(ws,t,true);let two=w::endpoint::<N>(ws,t,false);
    let k=two::scale();let l=b::loss(deployed,a::world::<D>(),left);let r=b::loss(target,a::world::<D>(),right);
    triangle(k,src,one,two,dst,l,r,w::cost::<N>(ws,t));
    reduce::<N,P,D>(pop::rows(ws),ws,idx,q,z,n,y,gen);
    assert(r==b::passes(pop::rows(ws),missed::<N,P,D>(ws,idx,q,z,n,y,gen)));
}
}
