//! Uniform bounded retry for the rich, stopped mixed application.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{actors as a,addressed::Address,forward::PublicPort,joint as g,joint_law as law,
    mixed as m,network_ideal as net,noise,offer_buffer as offer,population as pop,prices,
    queue_game as queue,stops,timed as t,traffic,two,wire_port as wire,workers as w};
use g::shared_bit as mass;
verus! {
pub type World<S,K>=t::World<S,K,a::Command,a::Output>;
pub type Policy<B,C>=t::Policy<a::System<B>,a::Command,a::Output,C>;
pub type Pair<S,R,K,L>=t::Pair<S,R,K,L,a::Command,a::Output>;
pub type Plan=law::Plans;
pub type Failure<S,K>=spec_fn(stops::Tape)->(S,Seq<K>);
pub open spec fn failure<S,K>(world:World<S,K>,z:t::Protocol<a::Command,a::Output>,quota:nat,stop:Failure<S,K>)
    ->spec_fn(stops::Tape)->bool{
    |tape:stops::Tape|{let(s,coins)=stop(tape);(z.test)(g::run(world,t::environment(z,quota),z.host,s,seq![],coins))}
}
pub open spec fn accepted<S,R,K,L>(world:World<S,K>,ws:w::Workers,plan:Plan,
    make:spec_fn(w::Rows)->Pair<S,R,K,L>,fail:spec_fn(stops::Tape)->bool)->nat{
    law::product(ws,plan,|u:w::Rows|g::bit(world,g::ltrial(make(u))))+stops::tally(ws,plan,stops::stops(fail))
}
proof fn image<S,R,K,L>(world:World<S,K>,law:crate::application::Law<Pair<S,R,K,L>>)
    ensures t::score(world,law)==mass::passes(law,|p:Pair<S,R,K,L>|g::bit(world,g::ltrial(p))==1),
    decreases law.len(),
{
    if law.len()>0{
        let f=|p:Pair<S,R,K,L>|g::ltrial(p);image(world,law.drop_last());
        assert(g::pushforward(law,f).drop_last() =~= g::pushforward(law.drop_last(),f));
    }
}
pub proof fn split<S,R,K,L>(world:World<S,K>,ws:w::Workers,plan:Plan,make:spec_fn(w::Rows)->Pair<S,R,K,L>,f:spec_fn(stops::Tape)->bool)
    requires law::admissible(ws,plan),
    ensures accepted(world,ws,plan,make,f)==law::scale(ws,plan)*t::score(world,g::pushforward(pop::rows(ws),make))
        +stops::tally(ws,plan,stops::stops(f)),
{
    let yes=|p:Pair<S,R,K,L>|g::bit(world,g::ltrial(p))==1;
    law::roster(ws,plan,make,yes);image(world,g::pushforward(pop::rows(ws),make));
    assert((|u:w::Rows|w::value(yes(make(u)))) =~= (|u:w::Rows|g::bit(world,g::ltrial(make(u)))));
}
pub proof fn application<N:noise::Primitives,D:Hash,P:PublicPort<Command=wire::Command,Reply=wire::Reply>,S,K,B,BI,C,CI>(
    deployed:World<S,K>,c:a::Config,p:m::Program,z:a::Observer,ports:a::Ports<B,C>,start:B,tape:Seq<C>,idx:Seq<Address>,q:queue::State<()>,
    x:t::Outside<S,K>,y:t::Outside<(net::State<P>,a::System<BI>),(net::Coin,CI)>,sim:a::Ports<BI,CI>,rules:offer::Rules,
    plan:Plan,real_stop:Failure<S,K>,ideal_stop:Failure<(net::State<P>,a::System<BI>),(net::Coin,CI)>,d:nat,caps:Seq<nat>)
    requires a::registered(c,p,idx),forall|u:w::Rows|#[trigger] (y.state)(u).1.1==a::initial(c),d>0,two::scale()>0,{
        let ws=m::honest(c.parties,p);let protocol=a::protocol(c,z);let backend=a::policy(c,ports);
        let test=t::tester::<D,_,_,_,_>(idx,q,protocol,backend,(start,a::initial(c)),tape);
        &&& w::good::<N>(ws) && law::admissible(ws,plan)
        &&& prices::priced::<N>(ws,test,d,caps)
    },
    ensures ({
        let ws=m::honest(c.parties,p);let protocol=a::protocol(c,z);let init=(start,a::initial(c));
        let src=t::source::<D,_,_,_,_>(a::policy(c,ports));
        let target=t::target::<P,D,_,_,_,_>(idx,rules,a::policy(c,sim));
        let l=|u:w::Rows|t::pair::<N,_,_,_,_,_,_>(ws,idx,q,protocol,init,tape,true,x,u);
        let r=|u:w::Rows|t::pair::<N,_,_,_,_,_,_>(ws,idx,q,protocol,init,tape,false,y,u);
        let left=failure(deployed,protocol,ws.len(),real_stop);let right=failure(target,protocol,ws.len(),ideal_stop);
        let failed=stops::tally(ws,plan,stops::stops(stops::disagree(left,right)));
        let cause=t::charges(deployed,src,g::pushforward(pop::rows(ws),l))+t::charges(target,src,g::pushforward(pop::rows(ws),r));
        let copies=law::scale(ws,plan);let mass=roster::support::mass(ws);
        &&& caps.len()==p.len() && law::all(ws,plan)==copies*mass+law::failed(ws,plan)
        &&& failed<=law::failed(ws,plan)
        &&& d*traffic::dist(accepted(deployed,ws,plan,l,left),accepted(target,ws,plan,r,right))
            <=copies*mass*prices::total(caps)+d*(copies*cause+failed)
    }),
{
    hide(traffic::dist);hide(t::charges);hide(t::tester);hide(w::cost);hide(w::views);hide(g::pushforward);
    let ws=m::honest(c.parties,p);let z0=a::protocol(c,z);let init=(start,a::initial(c));
    let backend=a::policy(c,ports);let sim0=a::policy(c,sim);
    let src=t::source::<D,_,_,_,_>(backend);let target=t::target::<P,D,_,_,_,_>(idx,rules,sim0);
    let test=t::tester::<D,_,_,_,_>(idx,q,z0,backend,init,tape);
    let l=|u:w::Rows|t::pair::<N,_,_,_,_,_,_>(ws,idx,q,z0,init,tape,true,x,u);
    let r=|u:w::Rows|t::pair::<N,_,_,_,_,_,_>(ws,idx,q,z0,init,tape,false,y,u);
    let ll=g::pushforward(pop::rows(ws),l);let rr=g::pushforward(pop::rows(ws),r);
    let left=failure(deployed,z0,ws.len(),real_stop);let right=failure(target,z0,ws.len(),ideal_stop);
    let failed=stops::tally(ws,plan,stops::stops(stops::disagree(left,right)));
    let copies=law::scale(ws,plan);let mass=roster::support::mass(ws);let k=two::scale();
    let cause=t::charges(deployed,src,ll)+t::charges(target,src,rr);let fee=w::cost::<N>(ws,test);
    t::application::<N,D,P,_,_,_,_,_,_,_,_>(deployed,ws,idx,q,z0,backend,init,tape,x,y,sim0,rules);
    split(deployed,ws,plan,l,left);split(target,ws,plan,r,right);
    stops::failure_bound(ws,plan,left,right);prices::bound::<N>(ws,test,d,caps);
    stops::combine(k,copies,t::score(deployed,ll),t::score(target,rr),stops::tally(ws,plan,stops::stops(left)),
        stops::tally(ws,plan,stops::stops(right)),failed,fee+k*cause);
    stops::substitute(k,d,accepted(deployed,ws,plan,l,left),accepted(target,ws,plan,r,right),copies,mass,cause,failed,fee,prices::total(caps));
    law::denominator(ws,plan);law::roster(ws,plan,|u:w::Rows|u,|_:w::Rows|true);
    m::same::<N>(c.parties,p,seq![],false);
}
}
