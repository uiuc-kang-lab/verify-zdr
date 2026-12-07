//! Public emission across reached changes of recipient configuration.
use vstd::prelude::*;
use confined_boundary::{composition::Transport,effects::Hash,noise_nk::Primitives};
use roster::{duplex::Frame,noise,traffic,workers as w};
use crate::{actors as a,comparison as cmp,designation as role,dynamic as x,emission as e,frame_backend as fb,
    hybrid as h,ideal_sender as sender,interleaved as i,joint as g,machine as m,queue_game as queue,schedule,timed};
verus! {
pub type Platform<P> = x::Platform<P,fb::Tickets,fb::Permit>;
pub type App = x::State<fb::Tickets,fb::Permit>;
pub enum Move {Mark(nat,role::Role),Honest(nat),Ordinary(nat),Return(nat,Frame),Send(sender::Call,bool),Public}
pub struct Policy {
    pub host:spec_fn(Seq<x::Notice>,e::History,g::Bytes)->e::Action,
    pub emit:spec_fn(Seq<x::Notice>,e::History,g::Bytes,e::Action,Seq<Move>)->Move,
}
pub struct State {pub app:App,pub own:Seq<Move>,pub attempts:e::Attempts}
pub open spec fn starts(own:Seq<Move>)->nat {own.filter(|v:Move|v is Honest || v is Ordinary).len()}
pub open spec fn decide(p:Policy,select:crate::complete::Choice,notes:Seq<x::Notice>,history:e::History,signal:g::Bytes,act:e::Action,own:Seq<Move>)->Move{
    let j=starts(own);
    if act matches timed::Action::Ordinary(schedule::Action::NextLaunch){
        if own.contains(Move::Mark(j,role::Role::Corrupt)){Move::Ordinary(j)}
        else if own.contains(Move::Mark(j,role::Role::Honest)){Move::Honest(j)}
        else{Move::Mark(j,select(notes,history,signal,j))}
    }else if act is Halt{Move::Public}else{
        match (p.emit)(notes,history,signal,act,own){
            Move::Send(c,on) if own.contains(Move::Honest(c.socket)) && !own.contains(Move::Send(c,true)) && !own.contains(Move::Send(c,false))
                && (c.flow is Request || own.contains(Move::Send(e::request(c.socket),true)) || own.contains(Move::Send(e::request(c.socket),false)))=>Move::Send(c,on),
            Move::Return(k,f) if own.contains(Move::Ordinary(k)) && !(exists|offer:Frame|#[trigger] own.contains(Move::Return(k,offer)))=>Move::Return(k,f),
            _=>Move::Public,
        }
    }
}
pub open spec fn turn<P:Primitives>(p:Platform<P>,z:Policy,s:State)->Option<(g::Bytes,g::Bytes,e::Action)>{
    let u=s.app.app;let cfg=x::setup(p,s.app);
    if u.tape.len()==0{None}else{match timed::environment(a::protocol(cfg.config,cfg.observer),cfg.idx.len())(u.history){
        None=>None,Some((b,t))=>{let act=(z.host)(s.app.notes,g::host_history(u.history),t);
            if act matches timed::Action::Ordinary(schedule::Action::NextLaunch) && starts(s.own)>=cfg.idx.len(){None}else{Some((b,t,act))}}
    }}
}
pub open spec fn chosen<P:Primitives>(z:Policy,p:Platform<P>,s:State,t:g::Bytes,act:e::Action)->Move{
    decide(z,p.designate,s.app.notes,g::host_history(s.app.app.history),t,act,s.own)
}
pub open spec fn expected(s:App,plan:x::Task)->Move{
    match plan {x::Task::Mark(j,r)=>Move::Mark(j,r),x::Task::OrdinaryStart(j)=>Move::Ordinary(j),
        x::Task::OrdinaryResponse(j,ok)=>Move::Return(j,if ok{s.app.seats[j as int].view.traffic.unwrap().0}else{None}),
        x::Task::Application(i::Plan::Show)=>Move::Public,x::Task::Application(i::Plan::Launch(j))=>Move::Honest(j),
        x::Task::Application(i::Plan::Request(j,op,_))=>Move::Send(e::request(j),op.is_some()),
        x::Task::Application(i::Plan::Response(j,r))=>Move::Send(e::response(j),r.is_some())}
}
pub open spec fn arm(m:Move)->Option<sender::Call>{match m{Move::Send(c,true)=>Some(c),_=>None}}
pub open spec fn apply<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,s:State,b:g::Bytes,t:g::Bytes,act:e::Action,which:Move)->State{
    let old=s.app;let u=old.app;let base=x::setup(p,old);let wire=sender::packet(es,arm(which));
    let app=match which{
        Move::Mark(j,r)=>x::marked(old,j,r),
        Move::Ordinary(j)=>if j<p.base.idx.len() && j<p.coins.len() && j==u.seats.len(){x::show::<D,_,_,_>(p,x::ordinary(p,old,j,t),b,t,act)}else{old},
        Move::Return(j,offer)=>if j<u.seats.len() && x::corrupt(old,j) && u.seats[j as int].phase is Response{
            let req=u.seats[j as int].view.traffic.unwrap().0;x::response(p,old,j,t,offer.is_some() && offer==req)
        }else{old},
        Move::Honest(j)=>if j==u.seats.len() && j<es.len(){
            let epoch=es[j as int];x::show::<D,_,_,_>(p,x::State{app:i::opened(u,epoch.history,epoch.keys.is_some()),..old},b,t,act)
        }else{old},
        Move::Public=>x::show::<D,_,_,_>(p,old,b,t,act),
        Move::Send(c,on)=>{let j=c.socket;
            if j>=u.seats.len() || !x::honest(old,j){old}else{
                let private=i::plan(base,u,b,act);
                match c.flow{
                    sender::Flow::Request if u.seats[j as int].phase is Request=>x::State{app:i::sent_request(u,j,wire,if on{e::record(private,c)}else{None}),..old},
                    sender::Flow::Response if u.seats[j as int].phase is Response=>x::State{app:i::sent_response(base,u,j,wire,if on{e::result(private,c)}else{None}),..old},
                    _=>old,
                }
            }
        }
    };
    State{app,own:s.own.push(which),attempts:match arm(which){Some(c)=>s.attempts.push((c,wire)),None=>s.attempts}}
}
pub open spec fn play<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,s:State,z:Policy,n:nat)->State decreases n{
    if n==0{s}else{match turn(p,z,s){None=>s,Some((b,t,act))=>play::<D,_>(es,p,apply::<D,_>(es,p,s,b,t,act,chosen(z,p,s,t,act)),z,(n-1) as nat)}}
}
pub type Label=Option<(e::Action,Move)>;
pub struct First {pub cut:nat,pub public:Label,pub candidate:Label}
pub open spec fn labels<P:Primitives>(p:Platform<P>,z:Policy,s:State)->(Label,Label){
    let u=s.app;
    (match turn(p,z,s){Some((_,t,a))=>Some((a,chosen(z,p,s,t,a))),None=>None},
     match i::turn(x::setup(p,u),u.app){Some((b,t,a))=>Some((a,expected(u,x::task(p,u,b,t,a)))),None=>None})
}
pub open spec fn first<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,s:State,z:Policy,n:nat,cut:nat)->Option<First> decreases n{
    if n==0{None}else{
        let(l,r)=labels(p,z,s);
        if l!=r{Some(First{cut,public:l,candidate:r})}
        else{match turn(p,z,s){None=>None,Some((b,t,a))=>first::<D,_>(es,p,apply::<D,_>(es,p,s,b,t,a,chosen(z,p,s,t,a)),z,(n-1) as nat,cut+1)}}
    }
}
pub open spec fn start<P:Primitives>(p:Platform<P>,tape:Seq<fb::Permit>)->State{
    State{app:x::initial(p,queue::fresh(()),fb::initial(),tape),own:seq![],attempts:seq![]}
}
pub open spec fn ballot<P:Primitives>(p:Platform<P>,u:App)->bool{
    (x::setup(p,u).observer.vote)(u.app.history,u.app.actor.1.saved,u.app.actor.1.inbox).0
}
pub open spec fn vote_epochs<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,tape:Seq<fb::Permit>,fuel:nat,z:Policy)->bool{
    ballot(p,play::<D,_>(es,p,start(p,tape),z,fuel).app)
}
pub open spec fn vote<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,p:Platform<P>,tape:Seq<fb::Permit>,fuel:nat,z:Policy,u:w::Rows)->bool{
    vote_epochs::<D,_>(sender::retained_epochs(h::channels::<N>(s,u,false)),p,tape,fuel,z)
}
pub open spec fn gap<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,p:Platform<P>,tape:Seq<fb::Permit>,fuel:nat,z:Policy,u:w::Rows)->nat{
    w::value(first::<D,_>(sender::retained_epochs(h::channels::<N>(s,u,false)),p,start(p,tape),z,fuel,0).is_some())
}
}
verus! {
pub open spec fn keyed(cs:Seq<m::Channel>,ph:Seq<m::Phase>)->bool{
    ph.len()==cs.len() && forall|j:int|0<=j<cs.len() && (ph[j] is Request || ph[j] is Response) ==> (#[trigger] cs[j]).state.keys.is_some()
}
proof fn preserve<S>(cs:Seq<m::Channel>,z:m::Driver<S>,st:m::State<S>,cmd:m::Command)
    requires keyed(cs,st.phases),ensures keyed(cs,m::step(cs,z,st,cmd).phases),
{
    let ph=m::step(cs,z,st,cmd).phases;
    assert forall|j:int|0<=j<cs.len() && (ph[j] is Request || ph[j] is Response) implies (#[trigger] cs[j]).state.keys.is_some() by{
        match cmd{m::Command::Local=>{},m::Command::Launch(k)=>{},m::Command::Submit(k,d,_)=>{if k==j{match d{m::Direction::Request=>{},m::Direction::Response=>{}}}}}
    }
}
pub proof fn same_step<D:Hash,P:Primitives>(cs:Seq<m::Channel>,p:Platform<P>,st:m::State<App>,s:State,b:g::Bytes,t:g::Bytes,act:e::Action)
    requires s.app==st.local,x::aligned(cs,st),keyed(cs,st.phases),cs.len()==p.coins.len(),cs.len()==p.base.idx.len(),
        forall|j:int|0<=j<cs.len() ==> !(#[trigger] cs[j]).bit,i::turn(x::setup(p,s.app),s.app.app)==Some((b,t,act)),
    ensures ({let task=x::task(p,s.app,b,t,act);let move_=expected(s.app,task);
        apply::<D,_>(sender::retained_epochs(cs),p,s,b,t,act,move_).app==x::direct::<D,_,_,_>(cs,p,s.app,b,t,act)}),
{
    let u=s.app;let z=x::setup(p,u);let task=x::task(p,u,b,t,act);let es=sender::retained_epochs(cs);
    x::step::<D,_,_,_>(cs,p,st,b,t,act);
    match task{
        x::Task::Mark(_,_)=>{},x::Task::OrdinaryStart(j)=>{assert(j==u.app.seats.len() && j<cs.len());},
        x::Task::OrdinaryResponse(j,ok)=>{assert(x::corrupt(u,j) && j<u.app.seats.len() && u.app.seats[j as int].phase is Response);
            if ok{assert(u.app.seats[j as int].view.traffic.unwrap().0.is_some());}},
        x::Task::Application(i::Plan::Launch(j))=>{assert(j==u.app.seats.len() && j<cs.len());assert(es[j as int]==cs[j as int].state);},
        x::Task::Application(i::Plan::Request(j,op,r))=>{
            assert(j<u.app.seats.len() && x::honest(u,j) && st.phases[j as int] is Request);
            assert(es[j as int]==cs[j as int].state && es[j as int].keys.is_some() && !cs[j as int].bit);
            match op{None=>{assert(r.is_none());},Some(v)=>{
                assert(r.is_some());i::request_at_cut(z,u.app,b,act,j,v,r.unwrap());assert(v.operand(false)==sender::operand(sender::Flow::Request));
            }}
        },
        x::Task::Application(i::Plan::Response(j,r))=>{
            assert(j<u.app.seats.len() && x::honest(u,j) && st.phases[j as int] is Response);
            assert(es[j as int]==cs[j as int].state && es[j as int].keys.is_some() && !cs[j as int].bit);
            if let Some(v)=r{i::protected_admission(z,u.app,b,act,j,v);assert(v.operand.operand(false)==sender::operand(sender::Flow::Response));}
        },x::Task::Application(i::Plan::Show)=>{}
    }
}
pub proof fn until<D:Hash,P:Primitives>(cs:Seq<m::Channel>,p:Platform<P>,st:m::State<App>,s:State,z:Policy,n:nat,cut:nat)
    requires s.app==st.local,x::aligned(cs,st),keyed(cs,st.phases),cs.len()==p.coins.len(),cs.len()==p.base.idx.len(),
        forall|j:int|0<=j<cs.len() ==> !(#[trigger] cs[j]).bit,
    ensures ({let es=sender::retained_epochs(cs);let diff=first::<D,_>(es,p,s,z,n,cut);
        &&& diff.is_none() ==> play::<D,_>(es,p,s,z,n).app==x::run::<D,_,_,_>(cs,p,st.local,n)
        &&& diff matches Some(x) ==> cut<=x.cut<cut+n && x.public!=x.candidate
    }),decreases n,
{
    let es=sender::retained_epochs(cs);let u=s.app;
    if n>0 && labels(p,z,s).0==labels(p,z,s).1{
        if let Some((b,t,act))=turn(p,z,s){
            assert(i::turn(x::setup(p,u),u.app)==Some((b,t,act)));
            let task=x::task(p,u,b,t,act);let cmd=x::command(task);let drv=x::driver::<D,_,_,_>(p);
            same_step::<D,_>(cs,p,st,s,b,t,act);x::step::<D,_,_,_>(cs,p,st,b,t,act);preserve(cs,drv,st,cmd);
            until::<D,_>(cs,p,m::step(cs,drv,st,cmd),apply::<D,_>(es,p,s,b,t,act,chosen(z,p,s,t,act)),z,(n-1) as nat,cut+1);
        }
    }
}
pub proof fn successful<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,p:Platform<P>,tape:Seq<fb::Permit>,fuel:nat,z:Policy)
    requires s.len()==p.base.idx.len(),s.len()==p.coins.len(),
    ensures traffic::dist(cmp::count::<N,D,_,_,_>(s,p,queue::fresh(()),fb::initial(),tape,fuel,false),
        w::integrate(h::laws(s),|u:w::Rows|w::value(vote::<N,D,_>(s,p,tape,fuel,z,u))))<=w::integrate(h::laws(s),|u:w::Rows|gap::<N,D,_>(s,p,tape,fuel,z,u)),
{
    let old=|u:w::Rows|{let st=cmp::end::<N,D,_,_,_>(s,p,queue::fresh(()),fb::initial(),tape,fuel,false,u);let obs=x::setup(p,st).observer;
        w::value((obs.vote)(st.app.history,st.app.actor.1.saved,st.app.actor.1.inbox).0)};
    let new=|u:w::Rows|w::value(vote::<N,D,_>(s,p,tape,fuel,z,u));let loss=|u:w::Rows|gap::<N,D,_>(s,p,tape,fuel,z,u);
    assert forall|u:w::Rows|h::supported(s,u) implies traffic::dist(1*old(u),1*new(u))<=#[trigger] loss(u) by{
        let cs=h::channels::<N>(s,u,false);sender::alt::<N>(s,u);let begin=start(p,tape);let st=m::initial(begin.app,s.len());
        until::<D,_>(cs,p,st,begin,z,fuel,0);if loss(u)==0{assert(new(u)==old(u));}else{if old(u)==0{}if new(u)==0{}}
    }
    assert(cmp::count::<N,D,_,_,_>(s,p,queue::fresh(()),fb::initial(),tape,fuel,false)==w::integrate(h::laws(s),old)) by{reveal(cmp::count);}
    h::gather(s,old,new,loss,1);
}
}
verus! {
// The fixed sender is actuated by the public choice even when private admission fails.
pub proof fn public_step<D:Hash,P:Primitives>(es:e::Epochs,fs:e::Epochs,p:Platform<P>,q:Platform<P>,s:State,v:State,
    b:g::Bytes,d:g::Bytes,t:g::Bytes,z:Policy)
    requires s.app.notes==v.app.notes,g::host_history(s.app.app.history)==g::host_history(v.app.app.history),
        s.own==v.own,p.designate==q.designate,s.attempts.len()==v.attempts.len(),
    ensures ({
        let act=(z.host)(s.app.notes,g::host_history(s.app.app.history),t);let next=(z.host)(v.app.notes,g::host_history(v.app.app.history),t);
        let a=chosen(z,p,s,t,act);let other=chosen(z,q,v,t,next);
        let left=apply::<D,_>(es,p,s,b,t,act,a);let right=apply::<D,_>(fs,q,v,d,t,next,other);
        &&& act==next && a==other && left.own==right.own && left.own==s.own.push(a)
        &&& left.attempts.len()==right.attempts.len() && left.attempts.len()==s.attempts.len()+(if arm(a).is_some(){1nat}else{0nat})
        &&& arm(a) matches Some(c) ==> left.attempts==s.attempts.push((c,sender::emit(es,c))) && right.attempts==v.attempts.push((c,sender::emit(fs,c)))
    }),
{}
pub proof fn addressed(z:Policy,rule:crate::complete::Choice,notes:Seq<x::Notice>,history:e::History,signal:g::Bytes,act:e::Action,own:Seq<Move>)
    ensures ({
        let a=decide(z,rule,notes,history,signal,act,own);
        &&& a matches Move::Send(c,_) ==> own.contains(Move::Honest(c.socket)) && !own.contains(Move::Send(c,true)) && !own.contains(Move::Send(c,false))
        &&& a matches Move::Return(k,_) ==> own.contains(Move::Ordinary(k)) && forall|offer:Frame|!#[trigger] own.contains(Move::Return(k,offer))
    }),
{}
pub proof fn reached<D:Hash,P:Primitives>(cs:Seq<m::Channel>,p:Platform<P>,st:m::State<App>,s:State,z:Policy,n:nat,cut:nat)
    requires s.app==st.local,x::aligned(cs,st),keyed(cs,st.phases),cs.len()==p.coins.len(),cs.len()==p.base.idx.len(),
        forall|j:int|0<=j<cs.len() ==> !(#[trigger] cs[j]).bit,
    ensures ({
        let es=sender::retained_epochs(cs);
        first::<D,_>(es,p,s,z,n,cut) matches Some(f) ==> {
            let k=(f.cut-cut) as nat;let here=play::<D,_>(es,p,s,z,k);
            &&& k<n && here.app==x::run::<D,_,_,_>(cs,p,st.local,k)
            &&& labels(p,z,here)==(f.public,f.candidate) && f.public!=f.candidate
        }
    }),decreases n,
{
    let es=sender::retained_epochs(cs);let u=s.app;
    if let Some(f)=first::<D,_>(es,p,s,z,n,cut){
        until::<D,_>(cs,p,st,s,z,n,cut);
        if labels(p,z,s).0==labels(p,z,s).1{
            let(b,t,act)=turn(p,z,s).unwrap();let drv=x::driver::<D,_,_,_>(p);let task=x::task(p,u,b,t,act);let cmd=x::command(task);
            let child=apply::<D,_>(es,p,s,b,t,act,chosen(z,p,s,t,act));let next=m::step(cs,drv,st,cmd);
            assert(i::turn(x::setup(p,u),u.app)==Some((b,t,act)));
            same_step::<D,_>(cs,p,st,s,b,t,act);x::step::<D,_,_,_>(cs,p,st,b,t,act);preserve(cs,drv,st,cmd);
            until::<D,_>(cs,p,next,child,z,(n-1) as nat,cut+1);
            reached::<D,_>(cs,p,next,child,z,(n-1) as nat,cut+1);
            let k=(f.cut-cut) as nat;assert(k>0 && (k-1) as nat==(f.cut-(cut+1)) as nat);
            assert(play::<D,_>(es,p,s,z,k)==play::<D,_>(es,p,child,z,(k-1) as nat));
            assert(x::run::<D,_,_,_>(cs,p,u,k)==x::run::<D,_,_,_>(cs,p,next.local,(k-1) as nat));
        }
    }
}
}
verus! {
pub proof fn chronological_step<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,s:State,b:g::Bytes,t:g::Bytes,act:e::Action,a:Move)
    requires x::current(p.base.config,s.app),
    ensures x::current(p.base.config,apply::<D,_>(es,p,s,b,t,act,a).app),
{
    let u=s.app;
    match a{
        Move::Ordinary(j) if j<p.base.idx.len() && j<p.coins.len() && j==u.app.seats.len()=>{
            let addr=p.base.idx[j as int];let coin=p.coins[j as int];
            let o=(p.begin)(addr,coin,u.notes,g::host_history(u.app.history),t);
            if let Some(c)=o.accepted{if x::fits(p,u,j,c) && x::history_matches(o.handshake,c.member.registration()){
                x::current_put(p.base.config,u,addr,j,c.member.registration().config());
            }}
            x::current_show::<D,_,_,_>(p,x::ordinary(p,u,j,t),b,t,act);
        },
        Move::Honest(j) if j==u.app.seats.len() && j<es.len()=>{
            let e=es[j as int];let open=x::State{app:i::opened(u.app,e.history,e.keys.is_some()),..u};
            x::current_show::<D,_,_,_>(p,open,b,t,act);
        },
        Move::Public=>x::current_show::<D,_,_,_>(p,u,b,t,act),_=>{}
    }
}
pub proof fn chronological<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,s:State,z:Policy,n:nat)
    requires x::current(p.base.config,s.app),
    ensures x::current(p.base.config,play::<D,_>(es,p,s,z,n).app),decreases n,
{
    if n>0{if let Some((b,t,act))=turn(p,z,s){let a=chosen(z,p,s,t,act);
        chronological_step::<D,_>(es,p,s,b,t,act,a);
        chronological::<D,_>(es,p,apply::<D,_>(es,p,s,b,t,act,a),z,(n-1) as nat);
    }}
}
}
verus! {
pub type Host=spec_fn(Seq<x::Notice>,e::History,g::Bytes)->e::Action;
pub open spec fn after_cancel(host:Host,who:u64,serial:u64,j:nat)->Policy{
    Policy{host,emit:|_:Seq<x::Notice>,h:e::History,_:g::Bytes,_:e::Action,own:Seq<Move>|
        if !own.contains(Move::Send(e::request(j),true)){Move::Send(e::request(j),true)}
        else if h.contains(e::observation(who,serial,crate::poll::Code::Cancel)){Move::Send(e::response(j),true)}else{Move::Public}}
}
// The gate's state represents the cancellation notice already delivered to the host and its own attempts.
pub open spec fn represents(g:&crate::public_native::Gate,history:e::History,own:Seq<Move>)->bool{
    let j=g.at() as nat;let (who,serial)=g.watch();
    &&& !own.contains(Move::Send(e::request(j),false)) && !own.contains(Move::Send(e::response(j),false))
    &&& g.issued().0==own.contains(Move::Send(e::request(j),true)) && g.issued().1==own.contains(Move::Send(e::response(j),true))
    &&& g.seen()==history.contains(e::observation(who,serial,crate::poll::Code::Cancel))
}
pub proof fn native_choice(g:&crate::public_native::Gate,host:Host,choose:crate::complete::Choice,notes:Seq<x::Notice>,history:e::History,signal:g::Bytes,act:e::Action,own:Seq<Move>)
    requires !(act is Halt),!(act matches timed::Action::Ordinary(schedule::Action::NextLaunch)),represents(g,history,own),
    ensures ({let (who,serial)=g.watch();let j=g.at() as nat;
        arm(decide(after_cancel(host,who,serial,j),choose,notes,history,signal,act,own))==if own.contains(Move::Honest(j)){g.pick()}else{None}}),
{}
pub fn dispatch_gate<P:Primitives,I:confined_boundary::effects::Io>(honest:bool,gate:&mut crate::public_native::Gate,
    client:&mut sender::Enrolled<P>,server:&mut sender::Enrolled<P>,io:&mut I)->(out:Option<bool>)
    requires old(client).address()==old(gate).at(),old(server).address()==old(gate).at(),
        old(client).direction()==sender::Flow::Request,old(client).transport().endpoint()==confined_boundary::handshake::Endpoint::Client,
        old(server).direction()==sender::Flow::Response,old(server).transport().endpoint()==confined_boundary::handshake::Endpoint::Server,
    ensures out.is_some()==(honest && old(gate).pick().is_some()),
        !honest ==> *final(gate)==*old(gate) && *final(client)==*old(client) && *final(server)==*old(server) && *final(io)==*old(io),
        old(gate).pick() matches Some(c) ==> honest ==> {
            let b=if c.flow is Request{old(client).transport()}else{old(server).transport()};
            let wire=confined_boundary::effects::frame(P::seal_model(b.send_key(),0,seq![],sender::operand(c.flow)));
            &&& c.socket==old(gate).at() && confined_boundary::effects::extension(old(io).observed(),final(io).observed(),wire)
            &&& out==Some(true) ==> final(io).observed()==old(io).observed()+wire
        },
{
    if honest{gate.attempt(client,server,io)}else{None}
}
}
verus! {
// At a reached stimulus the protected environment may choose a different input. The shared
// public host cannot change action or emission until a permitted public argument changes.
pub proof fn common_turn<P:Primitives>(p:Platform<P>,q:Platform<P>,s:State,v:State,z:Policy,b:g::Bytes,d:g::Bytes,t:g::Bytes)
    requires s.app.notes==v.app.notes,g::host_history(s.app.app.history)==g::host_history(v.app.app.history),s.own==v.own,
        p.designate==q.designate,p.base.idx.len()==q.base.idx.len(),s.app.app.tape.len()>0,v.app.app.tape.len()>0,
        timed::environment(a::protocol(s.app.active,x::setup(p,s.app).observer),p.base.idx.len())(s.app.app.history)==Some((b,t)),
        timed::environment(a::protocol(v.app.active,x::setup(q,v.app).observer),q.base.idx.len())(v.app.app.history)==Some((d,t)),
    ensures turn(p,z,s).is_none()==turn(q,z,v).is_none(),
        turn(p,z,s) matches Some((_,_,act)) ==> turn(q,z,v)==Some((d,t,act)) && chosen(z,p,s,t,act)==chosen(z,q,v,t,act),
{}
}
verus! {
pub proof fn immediate<D:Hash,P:Primitives>(es:e::Epochs,p:Platform<P>,s:State,z:Policy,n:nat,cut:nat)
    requires n>0,labels(p,z,s).0!=labels(p,z,s).1,
    ensures first::<D,_>(es,p,s,z,n,cut)==Some(First{cut,public:labels(p,z,s).0,candidate:labels(p,z,s).1}),
{}
}
