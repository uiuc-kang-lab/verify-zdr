//! Complete bounded-retry law for the interleaved, reached-send application.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{actors as a,exhausted_application as exhausted,failed,forward::PublicPort,hybrid as h,interleaved as i,
    joint as g,joint_law as law,machine as m,mixed_application as mixed,network_ideal as net,normalized,
    offer_buffer as offer,population as pop,prices,queue_game as queue,stops,timed as t,wire_port as wire};
use roster::{noise,support,traffic,two,workers as w};
verus! {

pub enum Cause {Stop,Signal,Event(t::Class)}
pub struct Difference {pub index:nat,pub cause:Cause}
pub open spec fn first(x:a::Full,y:a::Full,at:nat)->Option<Difference> decreases x.len()-at{
    if at>=x.len() || at>=y.len(){
        if x.len()==y.len(){None}else{Some(Difference{index:at,cause:Cause::Stop})}
    }else{
        let l=x[at as int];let r=y[at as int];
        if l.signal!=r.signal {Some(Difference{index:at,cause:Cause::Signal})}
        else if l.public!=r.public{Some(Difference{index:at,cause:Cause::Event(t::classify(l.public,r.public))})}
        else if l.private!=r.private{Some(Difference{index:at,cause:Cause::Event(t::Class::Private)})}
        else{first(x,y,at+1)}
    }
}
pub proof fn earliest(x:a::Full,y:a::Full,at:nat)
    requires at<=x.len(),at<=y.len(),x.take(at as int)==y.take(at as int),
    ensures first(x,y,at).is_none()==(x==y),
        first(x,y,at) matches Some(d) ==> at<=d.index && d.index<=x.len() && d.index<=y.len() &&
            x.take(d.index as int)==y.take(d.index as int) &&
            (d.cause is Stop)==(d.index==x.len() || d.index==y.len()) &&
            (d.cause is Stop ==> x.len()!=y.len()) &&
            (!(d.cause is Stop) ==> x[d.index as int]!=y[d.index as int]),
    decreases x.len()-at,
{
    if at<x.len() && at<y.len() && x[at as int]==y[at as int]{
        assert(x.take(at as int+1) =~= y.take(at as int+1));earliest(x,y,at+1);
    }else if at==x.len() && at==y.len(){assert(x.take(at as int) =~= x);assert(y.take(at as int) =~= y);}
}
pub open spec fn exterior<S,K>(world:mixed::World<S,K>,outside:t::Outside<S,K>,config:a::Config,observer:a::Observer,
    quota:nat,horizon:nat,u:w::Rows)->a::Full{
    let z=a::protocol(config,observer);
    g::run(world,t::environment(z,quota),z.host,(outside.state)(u),seq![],
        Seq::new(horizon,|j:int|(outside.coin)(u,j as nat)))
}
pub open spec fn reached<N:noise::Primitives,D:Hash,B,C>(s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,
    fuel:nat,arm:bool,u:w::Rows)->i::State<B,C>{
    let cs=h::channels::<N>(s,u,arm);let init=i::initial(z,q,backend,tape);
    i::run::<D,B,C>(cs,z,init,fuel)
}
pub open spec fn ballot(config:a::Config,observer:a::Observer,run:spec_fn(w::Rows)->a::Full)->w::Values{
    |u:w::Rows|w::value((a::protocol(config,observer).test)(run(u)))
}
pub open spec fn gaps<N:noise::Primitives,D:Hash,B,C>(s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,
    fuel:nat,arm:bool,out:spec_fn(w::Rows)->a::Full)->w::Values{
    |u:w::Rows|w::value(first(reached::<N,D,B,C>(s,z,q,backend,tape,fuel,arm,u).history,out(u),0).is_some())
}
pub open spec fn accepted(ws:w::Workers,plan:law::Plans,config:a::Config,z:a::Observer,run:spec_fn(w::Rows)->a::Full,
    fail:spec_fn(stops::Tape)->bool)->nat{
    law::product(ws,plan,ballot(config,z,run))+stops::tally(ws,plan,stops::stops(fail))
}
proof fn product(ws:w::Workers,plan:law::Plans,config:a::Config,z:a::Observer,run:spec_fn(w::Rows)->a::Full)
    requires law::admissible(ws,plan),
    ensures law::product(ws,plan,ballot(config,z,run))==law::scale(ws,plan)*w::integrate(ws,ballot(config,z,run)),
{
    let test=a::protocol(config,z).test;
    law::roster(ws,plan,run,test);pop::image(ws,run,test);
    assert(ballot(config,z,run) =~= (|u:w::Rows|w::value(test(run(u)))));
}
proof fn within<N:noise::Primitives,D:Hash,B,C>(s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,
    fuel:nat,arm:bool,out:spec_fn(w::Rows)->a::Full)
    requires z.idx.len()==s.len(),
    ensures traffic::dist(w::integrate(h::laws(s),ballot(z.config,z.observer,out)),
        h::score::<N,_>(s,seq![],i::driver::<D,B,C>(z),i::initial(z,q,backend,tape),fuel,arm))
        <=w::integrate(h::laws(s),gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,arm,out)),
{
    let driver=i::driver::<D,B,C>(z);let init=i::initial(z,q,backend,tape);
    let ext=ballot(z.config,z.observer,out);let inside=|u:w::Rows|h::vote(h::channels::<N>(s,u,arm)+seq![],driver,init,fuel);
    let gap=gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,arm,out);
    assert forall|u:w::Rows| h::supported(s,u) implies traffic::dist(1*ext(u),1*inside(u))<=#[trigger] gap(u) by{
        let cs=h::channels::<N>(s,u,arm);assert(cs+seq![] =~= cs);
        let st=reached::<N,D,B,C>(s,z,q,backend,tape,fuel,arm,u);
        let vid=st.history;assert(vid.take(0) =~= out(u).take(0));earliest(vid,out(u),0);
        // The dynamic adapter proves this on the actual machine execution.
        let start=m::initial(init,cs.len());
        assert(i::aligned(cs,start)) by{
            assert forall|j:int|0<=j<cs.len() implies #[trigger] start.phases[j]==m::Phase::Waiting by{}
        }
        i::correspondence::<D,B,C>(cs,z,start,fuel);
        i::replayed::<D,B,C>(cs,z,start,fuel);
        assert(st.actor.1==a::replay(z.config,vid));
        assert(inside(u)==w::value((a::protocol(z.config,z.observer).test)(vid)));
    }
    h::gather(s,ext,inside,gap,1);
}
proof fn numeric(d:nat,c:nat,m:nat,cap:nat,l:nat,r:nat,dl:nat,dr:nat,lc:nat,rc:nat,lf:nat,rf:nat,f:nat)
    requires traffic::dist(l,dl)<=lc,traffic::dist(r,dr)<=rc,d*traffic::dist(dl,dr)<=m*cap,
        lf<=rf+f,rf<=lf+f,
    ensures d*traffic::dist(c*l+lf,c*r+rf)<=c*m*cap+d*(c*(lc+rc)+f),
{
    let diff=traffic::dist(dl,dr);let discrepancy=lc+rc;
    assert(l<=r+diff+discrepancy && r<=l+diff+discrepancy);
    assert(c*l+lf<=c*r+rf+c*(diff+discrepancy)+f && c*r+rf<=c*l+lf+c*(diff+discrepancy)+f)
        by(nonlinear_arith) requires l<=r+diff+discrepancy,r<=l+diff+discrepancy,lf<=rf+f,rf<=lf+f;
    let delta=traffic::dist(c*l+lf,c*r+rf);
    assert(delta<=c*(diff+discrepancy)+f);
    assert(d*delta<=c*m*cap+d*(c*discrepancy+f)) by(nonlinear_arith) requires delta<=c*(diff+discrepancy)+f,d*diff<=m*cap;
}

// This internal condition belongs to the physical correspondence argument.
// The acceptance inequality charges only an actual first differing stopped row.
pub open spec fn consistent<N:noise::Primitives,D:Hash,B,C>(s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,b:B,tape:Seq<C>,
    fuel:nat,arm:bool)->bool{
    forall|u:w::Rows|h::supported(s,u) ==> !(#[trigger] reached::<N,D,B,C>(s,z,q,b,tape,fuel,arm,u)).inconsistent
}
pub open spec fn registered<B,C>(s:h::Roster,z:i::Setup<B,C>)->bool{
    let c=z.config;
    &&& z.idx.len()==s.len() && c.parties.initial.dom()==c.parties.corrupt.dom()
    &&& forall|a:g::Address|c.recipients.contains_key(a) ==> c.parties.corrupt.contains_key(#[trigger] c.recipients[a])
    &&& forall|n:int|0<=n<z.idx.len() ==> !c.recipients.contains_key((#[trigger] z.idx[n].attempt,z.idx[n].context))
}
pub open spec fn ideal_out<P:PublicPort,BI,CI>(c:a::Config,q:queue::State<()>,backend:BI,port:spec_fn(w::Rows)->P::State,
    coins:spec_fn(w::Rows,nat)->(net::Coin,CI))->t::Outside<(net::State<P>,a::System<BI>),(net::Coin,CI)>{
    t::Outside{state:|u:w::Rows|(net::initial::<P>(q,port(u)),(backend,a::initial(c))),coin:coins}
}
proof fn law_size(s:h::Roster) ensures h::laws(s).len()==s.len() decreases s.len(){if s.len()>0{law_size(s.drop_last());}}
pub proof fn application<N:noise::Primitives,D:Hash,P:PublicPort<Command=wire::Command,Reply=wire::Reply>,S,K,B,BR,BI,C,CI>(
    s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,fuel:nat,horizon:nat,
    deployed:mixed::World<(S,a::System<BR>),K>,x:t::Outside<(S,a::System<BR>),K>,sim:a::Ports<BI,CI>,
    sim_start:BI,sim_port:spec_fn(w::Rows)->P::State,sim_coins:spec_fn(w::Rows,nat)->(net::Coin,CI),rules:offer::Rules,
    plan:law::Plans,real_base:S,ideal_port:P::State,after_real:failed::Continuation<BR,K>,
    after_ideal:failed::Continuation<BI,(net::Coin,CI)>,d:nat,caps:Seq<nat>)
    requires registered(s,z),d>0,two::scale()>0,law::admissible(h::laws(s),plan),
        forall|u:w::Rows|h::supported(s,u) ==> #[trigger] (x.state)(u).1.1==a::initial(z.config),{
        let driver=i::driver::<D,B,C>(z);let init=i::initial(z,q,backend,tape);
        &&& h::valid::<N,_>(s,seq![],driver,init,fuel)
        &&& normalized::priced::<N,_>(s,seq![],driver,init,fuel,d,caps)
    },
    ensures ({
        let ws=h::laws(s);let c=z.config;let obs=z.observer;let protocol=a::protocol(c,obs);
        let target=t::target::<P,D,_,_,_,_>(z.idx,rules,a::policy(c,sim));
        let y=ideal_out::<P,BI,CI>(c,q,sim_start,sim_port,sim_coins);
        let l=|u:w::Rows|exterior(deployed,x,c,obs,z.idx.len(),horizon,u);
        let r=|u:w::Rows|exterior(target,y,c,obs,z.idx.len(),horizon,u);
        let lf=mixed::failure(deployed,protocol,z.idx.len(),failed::producer(real_base,c,ws,after_real));
        let rf=mixed::failure(target,protocol,z.idx.len(),failed::producer(net::initial::<P>(q,ideal_port),c,ws,after_ideal));
        let loss=w::integrate(ws,gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,true,l))+w::integrate(ws,gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,false,r));
        let f=exhausted::charged(ws,plan,lf,rf);let copies=law::scale(ws,plan);let mass=support::mass(ws);
        &&& caps.len()==s.len() && law::all(ws,plan)==copies*mass+law::failed(ws,plan) && f<=law::failed(ws,plan)
        &&& forall|u:stops::Tape,v:stops::Tape|#[trigger] crate::exhaustion::agrees(ws,u,v,0) ==> lf(u)==lf(v) && rf(u)==rf(v)
        &&& d*traffic::dist(accepted(ws,plan,c,obs,l,lf),accepted(ws,plan,c,obs,r,rf))
            <=copies*mass*prices::total(caps)+d*(copies*loss+f)
    }),
{
    hide(h::score);hide(traffic::dist);hide(w::integrate);hide(law::product);hide(stops::tally);
    let ws=h::laws(s);let c=z.config;let obs=z.observer;let protocol=a::protocol(c,obs);
    let target=t::target::<P,D,_,_,_,_>(z.idx,rules,a::policy(c,sim));let y=ideal_out::<P,BI,CI>(c,q,sim_start,sim_port,sim_coins);
    let l=|u:w::Rows|exterior(deployed,x,c,obs,z.idx.len(),horizon,u);let r=|u:w::Rows|exterior(target,y,c,obs,z.idx.len(),horizon,u);
    let lf=mixed::failure(deployed,protocol,z.idx.len(),failed::producer(real_base,c,ws,after_real));
    let rf=mixed::failure(target,protocol,z.idx.len(),failed::producer(net::initial::<P>(q,ideal_port),c,ws,after_ideal));
    assert forall|u:stops::Tape,v:stops::Tape|#[trigger] crate::exhaustion::agrees(ws,u,v,0) implies lf(u)==lf(v) && rf(u)==rf(v) by{
        assert(ws.len()==s.len()) by{law_size(s);}
        failed::stopped(real_base,c,ws,after_real,deployed,obs,u,v);
        failed::stopped(net::initial::<P>(q,ideal_port),c,ws,after_ideal,target,obs,u,v);
    }
    let dv=stops::disagree(lf,rf);let fail=exhausted::charged(ws,plan,lf,rf);
    failed::gates(ws,plan,dv);stops::failure_bound(ws,plan,lf,rf);
    assert((|_:bool,t:stops::Tape|if failed::failure(crate::exhaustion::scan(ws,t,0)).is_some() && dv(t){1nat}else{0nat}) =~=
        (|_:bool,t:stops::Tape|if failed::failure(crate::exhaustion::scan(ws,t,0)).is_some() && lf(t)!=rf(t){1nat}else{0nat}));
    assert(stops::tally(ws,plan,stops::stops(dv))==fail);
    within::<N,D,B,C>(s,z,q,backend,tape,fuel,true,l);within::<N,D,B,C>(s,z,q,backend,tape,fuel,false,r);
    let drv=i::driver::<D,B,C>(z);let init=i::initial(z,q,backend,tape);
    normalized::comparison::<N,_>(s,drv,init,fuel,d,caps);
    product(ws,plan,c,obs,l);product(ws,plan,c,obs,r);
    let left=w::integrate(ws,ballot(c,obs,l));let right=w::integrate(ws,ballot(c,obs,r));
    let dl=h::score::<N,_>(s,seq![],drv,init,fuel,true);let dr=h::score::<N,_>(s,seq![],drv,init,fuel,false);
    let lc=w::integrate(ws,gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,true,l));
    let rc=w::integrate(ws,gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,false,r));
    numeric(d,law::scale(ws,plan),support::mass(ws),prices::total(caps),left,right,dl,dr,lc,rc,
        stops::tally(ws,plan,stops::stops(lf)),stops::tally(ws,plan,stops::stops(rf)),fail);
    law::denominator(ws,plan);law::roster(ws,plan,|u:w::Rows|u,|_:w::Rows|true);
}
}
