//! One application and public policy on every reserved tape, even on exhaustion.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,support,traffic,workers as w};
use crate::{actors as a,decoding,dynamic_retry as retry,emission as p,exhaustion as ex,experiment,failed,frame_backend as frames,
    handles as resource,hybrid as h,ideal_sender as sender,interleaved as i,joint as g,joint_law as law,mixed_application as mixed,
    normalized,prices,queue_game as queue,setup as q,stops as f};
verus! {
pub open spec fn execute<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,
    policy:p::Policy,draws:f::Tape)->p::DriverState{
    p::play::<D>(resource::bank::<N>(s,draws),i::backed(z),p::start(z,tape),policy,fuel)
}
pub open spec fn vote<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,policy:p::Policy)->spec_fn(f::Tape)->bool{
    |draws:f::Tape|(a::protocol(z.config,z.observer).test)(execute::<N,D>(s,z,tape,fuel,policy,draws).app.history)
}
pub proof fn unused<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,policy:p::Policy,x:f::Tape,y:f::Tape)
    requires ex::agrees(h::laws(s),x,y,0),
    ensures execute::<N,D>(s,z,tape,fuel,policy,x)==execute::<N,D>(s,z,tape,fuel,policy,y),
{resource::unread(h::laws(s),x,y,0);}
// A proof-only stop just before the first public action that touches an unknown slot.
pub open spec fn address(m:p::Move)->Option<nat>{
    match m{p::Move::Launch(i)=>Some(i),p::Move::Send(c,true)=>Some(c.socket),_=>None}
}
pub open spec fn before<D:Hash>(es:p::Epochs,z:p::Setup,s:p::DriverState,pol:p::Policy,fuel:nat,n:nat)->(p::DriverState,nat)
    decreases fuel,
{
    if fuel==0{(s,0)}else{match i::turn(z,s.app){None=>(s,0),Some((input,signal,act))=>{
        let choice=p::decide(pol,g::host_history(s.app.history),signal,act,s.own);
        if address(choice) matches Some(i) && i>=n {(s,fuel)}else{
            before::<D>(es,z,p::step::<D>(es,z,s,input,signal,act,pol),pol,(fuel-1) as nat,n)
        }
    }}}
}
pub proof fn earlier<D:Hash>(xs:p::Epochs,ys:p::Epochs,z:p::Setup,s:p::DriverState,pol:p::Policy,fuel:nat,n:nat)
    requires n<=xs.len(),n<=ys.len(),xs.take(n as int)==ys.take(n as int),
    ensures before::<D>(xs,z,s,pol,fuel,n)==before::<D>(ys,z,s,pol,fuel,n),
        ({let cut=before::<D>(xs,z,s,pol,fuel,n);p::play::<D>(xs,z,s,pol,fuel)==p::play::<D>(xs,z,cut.0,pol,cut.1)}),
    decreases fuel,
{
    if fuel>0{if let Some((input,signal,act))=i::turn(z,s.app){
        let c=p::decide(pol,g::host_history(s.app.history),signal,act,s.own);
        if !(address(c) matches Some(j) && j>=n){
            if let Some(j)=address(c){assert(j<n);assert(xs[j as int]==xs.take(n as int)[j as int]);
                assert(ys[j as int]==ys.take(n as int)[j as int]);}
            match c{p::Move::Launch(_)=>{},p::Move::Send(_,_)=>{},p::Move::Public=>{}}
            assert(p::step::<D>(xs,z,s,input,signal,act,pol)==p::step::<D>(ys,z,s,input,signal,act,pol));
            earlier::<D>(xs,ys,z,p::step::<D>(xs,z,s,input,signal,act,pol),pol,(fuel-1) as nat,n);
        }
    }}
}
pub proof fn common_prefix<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,
    policy:p::Policy,x:f::Tape,y:f::Tape,n:nat)
    requires n<=s.len(),n<=resource::prefix(h::laws(s),x,0).len(),n<=resource::prefix(h::laws(s),y,0).len(),
        resource::prefix(h::laws(s),x,0).take(n as int)==resource::prefix(h::laws(s),y,0).take(n as int),
    ensures before::<D>(resource::bank::<N>(s,x),i::backed(z),p::start(z,tape),policy,fuel,n)
          ==before::<D>(resource::bank::<N>(s,y),i::backed(z),p::start(z,tape),policy,fuel,n),
{
    let a=resource::prefix(h::laws(s),x,0);let b=resource::prefix(h::laws(s),y,0);
    let xs=resource::bank::<N>(s,x);let ys=resource::bank::<N>(s,y);
    assert(xs.take(n as int) =~= ys.take(n as int)) by{
        assert forall|k:int|0<=k<n implies xs.take(n as int)[k]==ys.take(n as int)[k] by{
            assert(a[k]==a.take(n as int)[k] && b[k]==b.take(n as int)[k]);
        }
    }
    earlier::<D>(xs,ys,i::backed(z),p::start(z,tape),policy,fuel,n);
}
pub proof fn at_boundary<D:Hash>(es:p::Epochs,z:p::Setup,s:p::DriverState,pol:p::Policy,fuel:nat,n:nat)
    requires fuel>0,i::turn(z,s.app).is_some(),
        ({let (input,signal,act)=i::turn(z,s.app).unwrap();
          address(p::decide(pol,g::host_history(s.app.history),signal,act,s.own))==Some(n)}),
    ensures before::<D>(es,z,s,pol,fuel,n)==(s,fuel),
{}
pub proof fn same_driver<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,
    policy:p::Policy,draws:f::Tape)
    ensures execute::<N,D>(s,z,tape,fuel,policy,draws)==
        p::play::<D>(resource::bank::<N>(s,draws),i::backed(z),p::start(z,tape),policy,fuel),
{}
pub open spec fn total<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,policy:p::Policy,plan:law::Plans)->nat{
    let ws=h::laws(s);let test=vote::<N,D>(s,z,tape,fuel,policy);
    f::tally(ws,plan,|_:bool,t:f::Tape|w::value(test(t)))
}
pub proof fn counted<N:noise::Primitives,D:Hash>(s:h::Roster,z:p::Setup,tape:Seq<frames::Permit>,fuel:nat,policy:p::Policy,plan:law::Plans)
    ensures ({
        let ws=h::laws(s);let yes=|u:w::Rows|p::run::<N,D>(s,z,tape,fuel,policy,u);
        let all=vote::<N,D>(s,z,tape,fuel,policy);
        total::<N,D>(s,z,tape,fuel,policy,plan)==retry::accepted(ws,plan,z.config,z.observer,yes,all)
    }),
{
    let ws=h::laws(s);let yes=|u:w::Rows|p::run::<N,D>(s,z,tape,fuel,policy,u);
    let good=retry::ballot(z.config,z.observer,yes);let all=vote::<N,D>(s,z,tape,fuel,policy);
    let direct=|_:bool,t:f::Tape|w::value(all(t));let classified=decoding::stopped(ws,good,all);
    resource::width(s);
    assert forall|ok:bool,t:f::Tape|t.len()==ws.len() && ok==ex::passed(ws,t,0) implies #[trigger] direct(ok,t)==classified(ok,t) by{
        if ok{resource::installed::<N>(s,t);}
    }
    failed::congruent(ws,plan,direct,classified);decoding::tally(ws,plan,good,all);
}
pub open spec fn scoped<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:q::Outcome<S,K,T,L,BR,BI>,pol:p::Policy,d:nat)->q::Counts{
    let original=q::counts::<N,D,_,_,_,_,_,_>(o,d);
    match o{q::Outcome::Stopped(_)=>original,q::Outcome::Active(v)=>{
        let s=v.roster;let ws=h::laws(s);let z=i::backed(v.setup);let cfg=z.config;let obs=z.observer;
        let ext=|u:w::Rows|retry::exterior(v.deployed,v.outside,cfg,obs,z.idx.len(),v.horizon,u);
        let real_loss=w::integrate(ws,retry::gaps::<N,D,_,_>(s,z,queue::fresh(()),frames::initial(),v.tape,v.fuel,true,ext));
        let pol_loss=w::integrate(ws,|u:w::Rows|p::gap::<N,D>(s,v.setup,v.tape,v.fuel,pol,u));let k=law::scale(ws,v.plan);
        q::Counts{ideal:total::<N,D>(s,v.setup,v.tape,v.fuel,pol,v.plan),
            fee:k*support::mass(ws)*prices::total(v.caps)+d*(k*(real_loss+pol_loss)+law::failed(ws,v.plan)),..original}
    }}
}
pub proof fn conditional<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(o:q::Outcome<S,K,T,L,BR,BI>,pol:p::Policy,d:nat)
    requires d>0,q::qualified::<N,D,_,_,_,_,_,_>(o,d),
    ensures ({let r=scoped::<N,D,_,_,_,_,_,_>(o,pol,d);d*traffic::dist(r.real,r.ideal)<=r.fee &&
        r.tapes==q::counts::<N,D,_,_,_,_,_,_>(o,d).tapes && r.real==q::counts::<N,D,_,_,_,_,_,_>(o,d).real}),
{
    match o{q::Outcome::Stopped(_)=>{q::conditional::<N,D,_,_,_,_,_,_>(o,d);},q::Outcome::Active(v)=>{
        let s=v.roster;let ws=h::laws(s);let z=i::backed(v.setup);let cfg=z.config;let obs=z.observer;
        let q=queue::fresh(());let b=frames::initial();let ext=|u:w::Rows|retry::exterior(v.deployed,v.outside,cfg,obs,z.idx.len(),v.horizon,u);
        let installed=|u:w::Rows|experiment::installed::<N,D>(s,v.setup,v.tape,v.fuel,u).history;
        let pubrun=|u:w::Rows|p::run::<N,D>(s,v.setup,v.tape,v.fuel,pol,u);
        let real_vote=mixed::failure(v.deployed,a::protocol(cfg,obs),z.idx.len(),failed::producer(v.real_base,cfg,ws,v.after_real));
        let all=vote::<N,D>(s,v.setup,v.tape,v.fuel,pol);
        let left=w::integrate(ws,retry::ballot(cfg,obs,ext));let right=w::integrate(ws,retry::ballot(cfg,obs,pubrun));
        let real_loss=w::integrate(ws,retry::gaps::<N,D,_,_>(s,z,q,b,v.tape,v.fuel,true,ext));
        let pol_loss=w::integrate(ws,|u:w::Rows|p::gap::<N,D>(s,v.setup,v.tape,v.fuel,pol,u));
        let drv=i::driver::<D,_,_>(z);let init=i::initial(z,q,b,v.tape);
        let dl=h::score::<N,_>(s,seq![],drv,init,v.fuel,true);let dr=h::score::<N,_>(s,seq![],drv,init,v.fuel,false);
        let lf=f::tally(ws,v.plan,f::stops(real_vote));let rf=f::tally(ws,v.plan,f::stops(all));
        f::failure_bound(ws,v.plan,real_vote,all);counted::<N,D>(s,v.setup,v.tape,v.fuel,pol,v.plan);
        resource::width(s);retry::within::<N,D,_,_>(s,z,q,b,v.tape,v.fuel,true,ext);normalized::comparison::<N,_>(s,drv,init,v.fuel,d,v.caps);
        p::successful::<N,D>(s,v.setup,v.tape,v.fuel,pol);
        experiment::score::<N,D,_,_>(s,z,q,b,v.tape,v.fuel);
        assert(installed =~= experiment::candidate::<N,D,_,_>(s,z,q,b,v.tape,v.fuel));
        assert(traffic::dist(right,dr)<=pol_loss);
        retry::product(ws,v.plan,cfg,obs,pubrun);retry::product(ws,v.plan,cfg,obs,ext);
        retry::numeric(d,law::scale(ws,v.plan),support::mass(ws),prices::total(v.caps),left,right,dl,dr,real_loss,pol_loss,
            lf,rf,law::failed(ws,v.plan));
    }}
}
pub proof fn application<N:noise::Primitives,D:Hash,U,S,K,T,L,BR,BI>(rows:q::Law<U>,make:spec_fn(U)->q::Outcome<S,K,T,L,BR,BI>,
    pol:p::Policy,d:nat,common:nat)
    requires d>0,q::balanced(rows,|u:U|q::counts::<N,D,_,_,_,_,_,_>(make(u),d),common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> q::qualified::<N,D,_,_,_,_,_,_>(make(rows[j].0),d),
    ensures ({let get=|u:U|scoped::<N,D,_,_,_,_,_,_>(make(u),pol,d);
        &&& q::mix(rows,common,get,|x:q::Counts|x.tapes)==common*q::weight(rows)
        &&& d*traffic::dist(q::mix(rows,common,get,|x:q::Counts|x.real),q::mix(rows,common,get,|x:q::Counts|x.ideal))
            <=q::mix(rows,common,get,|x:q::Counts|x.fee)
    }),
{
    let get=|u:U|scoped::<N,D,_,_,_,_,_,_>(make(u),pol,d);
    assert forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 implies {
        let n=get(rows[j].0);d*traffic::dist(n.real,n.ideal)<=n.fee && q::divides(n.tapes,common)} by{
        conditional::<N,D,_,_,_,_,_,_>(make(rows[j].0),pol,d);
    }
    q::gather(rows,get,common,d);
}
}
