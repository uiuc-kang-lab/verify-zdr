//! Finite application bound for the exact-fill source and its matching simulator.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,eager,forward::PublicPort,joint as g,
    network_ideal as net,noise,order,population as pop,queue_game as e,schedule as s,traffic,two,workers as w};
use g::shared_bit as b;
verus! {

pub open spec fn vote<D:Hash>(t:a::Trial)->bool {
    (t.test)(g::run(order::world::<D>(),t.env,t.host,t.state,seq![],t.tape))
}
pub open spec fn tester<D:Hash>(idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat)->w::Test {
    |v:w::Views|vote::<D>(a::trial(v,idx,q,z,n))
}

proof fn side<N:noise::Primitives,D:Hash,S,C>(outside:g::World<S,C,s::Public,g::Bytes,s::Action>,
    law:a::Law<pop::Outside<S,C>>,ws:w::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,
    n:nat,arm:bool,x:pop::External<S,C>)
    requires b::identical_law(law,pop::source(ws,z,n,x)),
    ensures ({
        let score=b::accepts(outside,law);let mid=w::endpoint::<N>(ws,tester::<D>(idx,q,z,n),arm);
        let loss=b::loss(outside,order::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,arm,x));
        &&& score<=mid+loss && mid<=score+loss && b::passes(law,|_|true)==roster::support::mass(ws)
    }),
{
    let p=pop::pairs::<N,S,C>(ws,idx,q,z,n,arm,x);
    let l=g::pushforward(p,|p|g::ltrial(p));let r=g::pushforward(p,|p|g::rtrial(p));
    pop::right_law::<N,S,C>(ws,idx,q,z,n,arm,x);pop::left_law::<N,S,C>(ws,idx,q,z,n,arm,x);
    let f=|t:pop::Outside<S,C>|(t.test)(g::run(outside,t.env,t.host,t.state,seq![],t.tape));
    let test=|t:a::Trial|vote::<D>(t);
    assert(b::passes(law,f)==b::passes(l,f));
    assert((|t|if f(t){1nat}else{0nat}) =~= (|t|g::bit(outside,t)));
    assert((|t|if test(t){1nat}else{0nat}) =~= (|t|g::bit(order::world::<D>(),t)));
    assert(b::passes(r,test)==a::selection::<N>(ws,idx,q,z,n,arm,test));
    let v=tester::<D>(idx,q,z,n);
    assert((|u:w::Rows|w::value(test(a::trial(w::views::<N>(ws,u,arm),idx,q,z,n)))) =~=
        (|u:w::Rows|w::value(v(w::views::<N>(ws,u,arm)))));
    assert(b::passes(r,|_|true)==a::selection::<N>(ws,idx,q,z,n,arm,|_|true));
    a::mass(p);assert(b::passes(law,|_|true)==b::passes(l,|_|true));
    a::count::<N,D>(ws,idx,q,z,n,arm);g::joint_bound(outside,order::world::<D>(),p);
}

// ORIGINAL_BOUND_HELPERS

pub open spec fn missed<N:noise::Primitives,P:PublicPort,D:Hash>(ws:w::Workers,idx:Seq<Address>,
    q:e::State<()>,z:s::Schedule,n:nat,y:Setup<P>,gen:net::Generator<P>)->spec_fn(w::Rows)->bool {
    |u:w::Rows|{
        let t=a::trial(w::views::<N>(ws,u,false),idx,q,z,n);
        eager::missed::<P,D>(t.state,net::initial::<P>(q,(y.port)(u)),gen,z,t.tape,Seq::new(n,|i:int|(y.coins)(u,i as nat)))
    }
}

proof fn charge<N:noise::Primitives,P:PublicPort,D:Hash>(law:a::Law<w::Rows>, ws:w::Workers,idx:Seq<Address>,
    q:e::State<()>,z:s::Schedule,n:nat,y:Setup<P>,gen:net::Generator<P>)
    ensures b::loss(eager::world::<P,D>(idx,gen),order::world::<D>(),g::pushforward(law,
        pop::make::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,exterior(q,y))))==
        b::passes(law,missed::<N,P,D>(ws,idx,q,z,n,y,gen)),
    decreases law.len(),
{
    if law.len()>0 {
        let u=law.last().0;let v=w::views::<N>(ws,u,false);let t=a::trial(v,idx,q,z,n);
        let x=exterior(q,y);let mk=pop::make::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,x);
        let p=mk(u);pop::projection(t,x,u);
        net::common_start::<P>(v,idx,q,(y.port)(u));
        eager::histories::<P,D>(t.state,g::ltrial(p).state,gen,z,t.tape,g::ltrial(p).tape);
        symmetric(order::world::<D>(),eager::world::<P,D>(idx,gen),t.env,t.host,t.state,p.left,seq![],t.tape,g::ltrial(p).tape);
        let hit=missed::<N,P,D>(ws,idx,q,z,n,y,gen)(u);
        let cause=g::cause(eager::world::<P,D>(idx,gen),order::world::<D>(),p);
        assert(cause==if hit {Some(g::Difference::Public)}else{None});
        charge::<N,P,D>(law.drop_last(),ws,idx,q,z,n,y,gen);
        assert(g::pushforward(law,mk).drop_last() =~= g::pushforward(law.drop_last(),mk));
    }
}

// The generator is fixed for the comparison. Its inputs are the public
// simulator memory, command, port reply and allowed coins.
pub proof fn application<N:noise::Primitives,P:PublicPort,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,
    real_trials:a::Law<pop::Outside<S,C>>,ideal_trials:a::Law<pop::Outside<net::State<P>,net::Coin>>,
    x:pop::External<S,C>,y:Setup<P>,gen:net::Generator<P>,ws:w::Workers,idx:Seq<Address>,
    q:e::State<()>,z:s::Schedule,n:nat)
    requires w::good::<N>(ws),roster::support::mass(ws)>0,
        b::identical_law(real_trials,pop::source(ws,z,n,x)),
        b::identical_law(ideal_trials,pop::source(ws,z,n,exterior(q,y))),
    ensures ({
        let k=two::scale();let target=eager::world::<P,D>(idx,gen);
        let actual=b::loss(deployed,order::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
        let reads=b::passes(pop::rows(ws),missed::<N,P,D>(ws,idx,q,z,n,y,gen));
        &&& traffic::dist(k*b::accepts(deployed,real_trials),k*b::accepts(target,ideal_trials))
            <=w::cost::<N>(ws,tester::<D>(idx,q,z,n))+k*(actual+reads)
        &&& b::passes(real_trials,|_|true)==roster::support::mass(ws)
        &&& b::passes(ideal_trials,|_|true)==roster::support::mass(ws)
    }),
{
    hide(w::cost);hide(traffic::dist);hide(b::loss);hide(b::accepts);hide(b::passes);
    hide(pop::source);hide(pop::rows);hide(tester);
    let target=eager::world::<P,D>(idx,gen);let f=tester::<D>(idx,q,z,n);let k=two::scale();
    let left=pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x);
    let right=pop::pairs::<N,net::State<P>,net::Coin>(ws,idx,q,z,n,false,exterior(q,y));
    side::<N,D,S,C>(deployed,real_trials,ws,idx,q,z,n,true,x);
    side::<N,D,net::State<P>,net::Coin>(target,ideal_trials,ws,idx,q,z,n,false,exterior(q,y));
    w::comparison::<N>(ws,f);
    triangle(k,b::accepts(deployed,real_trials),w::endpoint::<N>(ws,f,true),w::endpoint::<N>(ws,f,false),
        b::accepts(target,ideal_trials),b::loss(deployed,order::world::<D>(),left),b::loss(target,order::world::<D>(),right),w::cost::<N>(ws,f));
    charge::<N,P,D>(pop::rows(ws),ws,idx,q,z,n,y,gen);
}
}
