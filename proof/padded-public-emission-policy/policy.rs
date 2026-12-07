//! Independent public dispatch with the exact protected candidate as comparison.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use roster::{noise,traffic,workers as w};
use crate::{actors as a,dynamic_retry as retry,experiment as ex,frame_backend as frames,hybrid as h,ideal_sender as sender,
    interleaved as i,joint as g,joint_law as law,machine as m,poll,queue_game as queue,schedule,timed};
verus! {
pub enum Move{Public,Launch(nat),Send(sender::Call,bool)}
pub type History=g::HostHistory<a::Event>;
pub type Action=timed::Action<a::Command>;
pub type Policy=spec_fn(History,g::Bytes,Action,Seq<Move>)->Move;
pub open spec fn request(i:nat)->sender::Call{sender::Call{socket:i,flow:sender::Flow::Request}}
pub open spec fn response(i:nat)->sender::Call{sender::Call{socket:i,flow:sender::Flow::Response}}
pub open spec fn arm(m:Move)->Option<sender::Call>{match m{Move::Send(c,true)=>Some(c),_=>None}}
pub open spec fn expected(p:i::Plan)->Move{
    match p{i::Plan::Show=>Move::Public,i::Plan::Launch(i)=>Move::Launch(i),
        i::Plan::Request(i,op,_)=>Move::Send(request(i),op.is_some()),
        i::Plan::Response(i,r)=>Move::Send(response(i),r.is_some())}
}
// Process public launch order and the driver's own one-use attempts only.
pub open spec fn decide(p:Policy,h:History,signal:g::Bytes,act:Action,own:Seq<Move>)->Move{
    let starts=own.filter(|x:Move|x is Launch).len();
    if act matches timed::Action::Ordinary(schedule::Action::NextLaunch){Move::Launch(starts)}
    else if act is Halt{Move::Public}else{match p(h,signal,act,own){
        Move::Send(c,on) if c.socket<starts && !own.contains(Move::Send(c,false)) && !own.contains(Move::Send(c,true))
            && (c.flow is Request || own.contains(Move::Send(request(c.socket),false)) || own.contains(Move::Send(request(c.socket),true)))=>Move::Send(c,on),
        _=>Move::Public}}
}
// A specific fixed policy. It consults only an earlier returned poll observation,
// its public encoding and addressed routing configuration. No readiness oracle.
pub open spec fn observation(who:u64,serial:u64,code:poll::Code)->(g::Bytes,a::Event){
    let bytes=vstd::bytes::spec_u64_to_le_bytes(serial).push(poll::tag(code));
    let cmd=a::Command{id:who as nat,data:bytes};
    (seq![0xd7u8]+vstd::bytes::spec_u64_to_le_bytes(who)+bytes,timed::Visible::Extra(a::Output::Ran(cmd,None)))
}
pub open spec fn after_notice(who:u64,serial:u64,code:poll::Code,socket:nat)->Policy{
    |h:History,_:g::Bytes,_:Action,own:Seq<Move>|if !own.contains(Move::Send(request(socket),true)){Move::Send(request(socket),true)}else if h.contains(observation(who,serial,code)){Move::Send(response(socket),true)}else{Move::Public}
}
pub proof fn observed(n:poll::Notice,h:History,signal:g::Bytes,act:Action,own:Seq<Move>,socket:nat)
    requires own.contains(Move::Send(request(socket),true)),
    ensures ({let (w,k,c)=n.fields();let p=after_notice(w,k,c,socket);
        &&& observation(w,k,c)==(poll::signal(n),poll::visible(n))
        &&& p(h.push((poll::signal(n),poll::visible(n))),signal,act,own)==Move::Send(response(socket),true)
        &&& !h.contains((poll::signal(n),poll::visible(n))) ==> p(h,signal,act,own)==Move::Public
    }),
{assert(h.push((poll::signal(n),poll::visible(n)))[h.len() as int]==(poll::signal(n),poll::visible(n)));}
// The existing registered monitor adds its notification to the host history
// before the next decision. Private delivery rows stay outside the policy.
pub proof fn reported<D:Hash,B,C>(base:i::Setup<B,C>,u:i::State<B,C>,n:poll::Notice,input:g::Bytes,socket:nat,
    own:Seq<Move>,signal:g::Bytes,act:Action)
    requires u.tape.len()>0,u.actor.1==a::replay(base.config,u.history),
        base.config.parties.corrupt.contains_key(n.command().id),base.config.parties.corrupt[n.command().id]==poll::reporter(),
        u.actor.1.saved.contains_key(n.command().id),a::mail(u.actor.1,n.command().id).len()==0,
        timed::environment(a::protocol(base.config,poll::forward(base.observer,n.fields().0)),base.idx.len())(u.history)==Some((input,poll::signal(n))),
        !(act is Halt),!(act matches timed::Action::Ordinary(schedule::Action::NextLaunch)),socket<own.filter(|x:Move|x is Launch).len(),
        own.contains(Move::Send(request(socket),true)),!own.contains(Move::Send(response(socket),true)),!own.contains(Move::Send(response(socket),false)),
        !g::host_history(u.history).contains((poll::signal(n),poll::visible(n))),
    ensures ({
        let z=poll::monitored(base,n.fields().0);let driver=i::driver::<D,B,C>(z);
        let reached=(driver.receive)(u,m::Event::Local);let (w,k,c)=n.fields();let p=after_notice(w,k,c,socket);
        &&& decide(p,g::host_history(u.history),signal,act,own)==Move::Public
        &&& decide(p,g::host_history(reached.history),signal,act,own)==Move::Send(response(socket),true)
    }),
{
    poll::rich::<D,B,C>(base,u,n,input);
    let z=poll::monitored(base,n.fields().0);let v=(i::driver::<D,B,C>(z).receive)(u,m::Event::Local);
    assert(g::host_history(v.history) =~= g::host_history(u.history).push((poll::signal(n),poll::visible(n))));
    observed(n,g::host_history(u.history),signal,act,own,socket);
}
pub open spec fn record(p:i::Plan,c:sender::Call)->Option<Seq<u8>>{
    match p{i::Plan::Request(j,_,r) if c.flow is Request && j==c.socket=>r,_=>None}
}
pub open spec fn result(p:i::Plan,c:sender::Call)->Option<i::ResultRecord>{
    match p{i::Plan::Response(j,r) if c.flow is Response && j==c.socket=>r,_=>None}
}
pub type State=i::State<frames::Tickets,frames::Permit>;
pub type Setup=i::Setup<frames::Tickets,frames::Permit>;
pub type Epochs=Seq<crate::delayed::Parked>;
pub type Attempts=Seq<(sender::Call,roster::duplex::Frame)>;
pub struct DriverState{pub app:State,pub own:Seq<Move>,pub attempts:Attempts}
pub open spec fn step<D:Hash>(epochs:Epochs,z:Setup,s:DriverState,input:g::Bytes,signal:g::Bytes,act:Action,p:Policy)->DriverState{
    let u=s.app;let decision=decide(p,g::host_history(u.history),signal,act,s.own);
    let wire=sender::packet(epochs,arm(decision));
    let attempts=match arm(decision){Some(c)=>s.attempts.push((c,wire)),None=>s.attempts};
    let app=match decision{
        Move::Public=>i::visible::<D,_,_>(z,u,input,signal,act),
        Move::Launch(j)=>if j==u.seats.len() && j<epochs.len(){let e=epochs[j as int];i::visible::<D,_,_>(z,i::opened(u,e.history,e.keys.is_some()),input,signal,act)}else{u},
        Move::Send(c,on)=>{
            // The actuator receives the public proposal; private admission only
            // supplies the protected record for an existing session's queue.
            let j=c.socket;
            if j>=u.seats.len(){u}else{match c.flow{
                sender::Flow::Request if u.seats[j as int].phase is Request=>
                    i::sent_request(u,j,wire,if on{record(i::plan(z,u,input,act),c)}else{None}),
                sender::Flow::Response if u.seats[j as int].phase is Response=>
                    i::sent_response(z,u,j,wire,if on{result(i::plan(z,u,input,act),c)}else{None}),
                _=>u,
            }}
        }
    };
    DriverState{app,own:s.own.push(decision),attempts}
}
pub open spec fn play<D:Hash>(es:Epochs,z:Setup,s:DriverState,p:Policy,fuel:nat)->DriverState decreases fuel{
    if fuel==0{s}else{match i::turn(z,s.app){None=>s,Some((input,signal,act))=>play::<D>(es,z,step::<D>(es,z,s,input,signal,act,p),p,(fuel-1) as nat)}}
}
pub enum Cause{Emission,Routing}
pub struct Divergence{pub cut:nat,pub cause:Cause,pub public:Move,pub candidate:Move}
pub open spec fn first<D:Hash>(es:Epochs,z:Setup,s:DriverState,p:Policy,fuel:nat,cut:nat)->Option<Divergence> decreases fuel{
    if fuel==0{None}else{match i::turn(z,s.app){None=>None,Some((input,signal,act))=>{
        let public=decide(p,g::host_history(s.app.history),signal,act,s.own);
        let candidate=expected(i::plan(z,s.app,input,act));
        if public!=candidate{Some(Divergence{cut,cause:if arm(public)!=arm(candidate){Cause::Emission}else{Cause::Routing},public,candidate})}
        else{first::<D>(es,z,step::<D>(es,z,s,input,signal,act,p),p,(fuel-1) as nat,cut+1)}
    }}}
}
pub proof fn immediate<D:Hash>(es:Epochs,z:Setup,s:DriverState,p:Policy,cut:nat,input:g::Bytes,signal:g::Bytes,act:Action)
    requires i::turn(z,s.app)==Some((input,signal,act)),
        decide(p,g::host_history(s.app.history),signal,act,s.own)!=expected(i::plan(z,s.app,input,act)),
    ensures first::<D>(es,z,s,p,1,cut) matches Some(x) && x.cut==cut &&
        x.public==decide(p,g::host_history(s.app.history),signal,act,s.own) && x.candidate==expected(i::plan(z,s.app,input,act)),
{}
pub proof fn same_step<D:Hash>(es:Epochs,z:Setup,s:DriverState,p:Policy,input:g::Bytes,signal:g::Bytes,act:Action)
    requires decide(p,g::host_history(s.app.history),signal,act,s.own)==expected(i::plan(z,s.app,input,act)),
    ensures step::<D>(es,z,s,input,signal,act,p).app==sender::release::<D,_,_>(es,z,s.app,input,signal,act),
{
    let u=s.app;let plan=i::plan(z,u,input,act);
    match plan{i::Plan::Request(j,op,r)=>{
        assert(j<u.seats.len() && u.seats[j as int].phase is Request);
        if op.is_none(){assert(sender::packet(es,None).is_none());}
    },i::Plan::Response(j,r)=>{assert(j<u.seats.len() && u.seats[j as int].phase is Response);},_=>{}}
}
pub proof fn until<D:Hash>(es:Epochs,z:Setup,s:DriverState,p:Policy,fuel:nat,cut:nat)
    ensures first::<D>(es,z,s,p,fuel,cut).is_none() ==> play::<D>(es,z,s,p,fuel).app==sender::run::<D,_,_>(es,z,s.app,fuel),
        first::<D>(es,z,s,p,fuel,cut) matches Some(x) ==> cut<=x.cut<cut+fuel && x.public!=x.candidate &&
            (x.cause is Emission)==(arm(x.public)!=arm(x.candidate)),
    decreases fuel,
{
    if fuel>0{if let Some((input,signal,act))=i::turn(z,s.app){
        if decide(p,g::host_history(s.app.history),signal,act,s.own)==expected(i::plan(z,s.app,input,act)){
            same_step::<D>(es,z,s,p,input,signal,act);
            until::<D>(es,z,step::<D>(es,z,s,input,signal,act,p),p,(fuel-1) as nat,cut+1);
        }
    }}
}
// This conclusion applies on all cuts, including divergence. The physical keys
// can affect the returned bytes; they do not affect the selected attempt.
pub proof fn public_step<D:Hash>(es:Epochs,other:Epochs,z:Setup,z2:Setup,s:DriverState,t:DriverState,left:g::Bytes,right:g::Bytes,
    p:Policy,sg:g::Bytes,act:Action)
    requires g::host_history(s.app.history)==g::host_history(t.app.history),s.own==t.own,s.attempts==t.attempts,
    ensures ({
        let decision=decide(p,g::host_history(s.app.history),sg,act,s.own);let a=step::<D>(es,z,s,left,sg,act,p);
        let b=step::<D>(other,z2,t,right,sg,act,p);
        &&& a.own==b.own && a.own==s.own.push(decision)
        &&& a.attempts.len()==b.attempts.len() && a.attempts.len()==s.attempts.len()+(if arm(decision).is_some(){1nat}else{0nat})
        &&& arm(decision) matches Some(c) ==> a.attempts==s.attempts.push((c,sender::emit(es,c))) &&
            b.attempts==t.attempts.push((c,sender::emit(other,c)))
        &&& es==other ==> a.attempts==b.attempts
    }),
{}
pub proof fn crossed(p:Policy,z:Setup,x:State,y:State,left:g::Bytes,right:g::Bytes,sg:g::Bytes,act:Action,own:Seq<Move>)
    requires g::host_history(x.history)==g::host_history(y.history),
        arm(expected(i::plan(z,x,left,act)))!=arm(expected(i::plan(z,y,right,act))),
    ensures decide(p,g::host_history(x.history),sg,act,own)==decide(p,g::host_history(y.history),sg,act,own),
        arm(decide(p,g::host_history(x.history),sg,act,own))!=arm(expected(i::plan(z,x,left,act))) ||
        arm(decide(p,g::host_history(y.history),sg,act,own))!=arm(expected(i::plan(z,y,right,act))),
{}
pub proof fn hidden_launch(p:Policy,u:State,h1:roster::stopped::History,h2:roster::stopped::History,sg:g::Bytes,act:Action,own:Seq<Move>)
    ensures i::phases(i::opened(u,h1,true))!=i::phases(i::opened(u,h2,false)),
        decide(p,g::host_history(i::opened(u,h1,true).history),sg,act,own)==decide(p,g::host_history(i::opened(u,h2,false).history),sg,act,own),
{
    assert(i::phases(i::opened(u,h1,true))[u.seats.len() as int] is Request);
    assert(i::phases(i::opened(u,h2,false))[u.seats.len() as int] is Ended);
}
pub proof fn request_fork(p:Policy,z:Setup,u:State,valid:g::Bytes,invalid:g::Bytes,s:roster::selected::Send,sg:g::Bytes,act:Action,own:Seq<Move>,socket:nat)
    requires !(act is Halt),!(act matches timed::Action::Ordinary(schedule::Action::NextLaunch)),
        (z.route)(i::phases(u),g::host_history(u.history),act)==i::Job::Request(socket),
        socket<u.seats.len(),u.seats[socket as int].phase is Request,
        crate::delayed::matches_body(s,16392,valid),invalid.len()>16392,
    ensures arm(expected(i::plan(z,u,valid,act)))==Some(request(socket)),arm(expected(i::plan(z,u,invalid,act))).is_none(),
        arm(decide(p,g::host_history(u.history),sg,act,own))!=arm(expected(i::plan(z,u,valid,act))) ||
        arm(decide(p,g::host_history(u.history),sg,act,own))!=arm(expected(i::plan(z,u,invalid,act))),
{
    assert(exists|v:roster::selected::Send|crate::delayed::matches_body(v,16392,valid));
    assert forall|v:roster::selected::Send|!#[trigger] crate::delayed::matches_body(v,16392,invalid) by{}
    crossed(p,z,u,u,valid,invalid,sg,act,own);
}
pub open spec fn start(z:Setup,tape:Seq<frames::Permit>)->DriverState{
    DriverState{app:i::initial(i::backed(z),queue::fresh(()),frames::initial(),tape),own:seq![],attempts:seq![]}
}
pub open spec fn run<N:noise::Primitives,D:Hash>(s:h::Roster,z:Setup,tape:Seq<frames::Permit>,fuel:nat,p:Policy,u:w::Rows)->a::Full{
    play::<D>(sender::retained_epochs(h::channels::<N>(s,u,false)),i::backed(z),start(z,tape),p,fuel).app.history
}
pub open spec fn gap<N:noise::Primitives,D:Hash>(s:h::Roster,z:Setup,tape:Seq<frames::Permit>,fuel:nat,p:Policy,u:w::Rows)->nat{
    w::value(first::<D>(sender::retained_epochs(h::channels::<N>(s,u,false)),i::backed(z),start(z,tape),p,fuel,0).is_some())
}
pub proof fn successful<N:noise::Primitives,D:Hash>(s:h::Roster,z:Setup,tape:Seq<frames::Permit>,fuel:nat,p:Policy)
    ensures ({
        let old=|u:w::Rows|ex::installed::<N,D>(s,z,tape,fuel,u).history;
        let new=|u:w::Rows|run::<N,D>(s,z,tape,fuel,p,u);
        let ws=h::laws(s);
        traffic::dist(w::integrate(ws,retry::ballot(z.config,z.observer,old)),w::integrate(ws,retry::ballot(z.config,z.observer,new)))
        <=w::integrate(ws,|u:w::Rows|gap::<N,D>(s,z,tape,fuel,p,u))
    }),
{
    let old=|u:w::Rows|ex::installed::<N,D>(s,z,tape,fuel,u).history;let new=|u:w::Rows|run::<N,D>(s,z,tape,fuel,p,u);
    let l=retry::ballot(z.config,z.observer,old);let r=retry::ballot(z.config,z.observer,new);
    let loss=|u:w::Rows|gap::<N,D>(s,z,tape,fuel,p,u);
    assert forall|u:w::Rows|h::supported(s,u) implies traffic::dist(1*l(u),1*r(u))<=#[trigger] loss(u) by{
        until::<D>(sender::retained_epochs(h::channels::<N>(s,u,false)),i::backed(z),start(z,tape),p,fuel,0);
        if loss(u)==0{assert(old(u)==new(u));}else{if l(u)==0{} if r(u)==0{}}
    }
    h::gather(s,l,r,loss,1);
}
pub proof fn full<N:noise::Primitives,D:Hash>(s:h::Roster,z:Setup,tape:Seq<frames::Permit>,fuel:nat,p:Policy,plan:law::Plans,fail:spec_fn(crate::stops::Tape)->bool)
    requires law::admissible(h::laws(s),plan),
    ensures ({
        let ws=h::laws(s);let old=|u:w::Rows|ex::installed::<N,D>(s,z,tape,fuel,u).history;let new=|u:w::Rows|run::<N,D>(s,z,tape,fuel,p,u);
        traffic::dist(retry::accepted(ws,plan,z.config,z.observer,old,fail),retry::accepted(ws,plan,z.config,z.observer,new,fail))
         <=law::scale(ws,plan)*w::integrate(ws,|u:w::Rows|gap::<N,D>(s,z,tape,fuel,p,u))
    }),
{
    let ws=h::laws(s);let old=|u:w::Rows|ex::installed::<N,D>(s,z,tape,fuel,u).history;let new=|u:w::Rows|run::<N,D>(s,z,tape,fuel,p,u);
    let l=w::integrate(ws,retry::ballot(z.config,z.observer,old));let r=w::integrate(ws,retry::ballot(z.config,z.observer,new));
    let loss=w::integrate(ws,|u:w::Rows|gap::<N,D>(s,z,tape,fuel,p,u));let k=law::scale(ws,plan);
    successful::<N,D>(s,z,tape,fuel,p);retry::product(ws,plan,z.config,z.observer,old);retry::product(ws,plan,z.config,z.observer,new);
    roster::continuation::scaled(l,r,k);
    assert(k*traffic::dist(l,r)<=k*loss) by(nonlinear_arith) requires traffic::dist(l,r)<=loss;
}
}
