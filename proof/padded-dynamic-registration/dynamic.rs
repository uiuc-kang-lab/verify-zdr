//! A mixed stopped execution carries its active recipient map and current actor state.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives,composition::Transport};
use crate::{actors as a,addressed::Address,application as app,confirmation as conf,designation as d,entry,
    ideal,interleaved as i,joint as g,machine as m,mixed as mix,peer,queue_game as queue,registration as reg,schedule,timed,wire_port as wire};
use roster::{duplex::Frame,stopped::History};
verus! {
pub type Bytes=Seq<u8>;
pub enum Notice {Role(nat,d::Role),CorruptStart(nat,Bytes,bool)}
pub struct Candidate<P:Primitives>{pub member:entry::Bound<P>}
pub struct Open<P:Primitives>{pub handshake:History,pub accepted:Option<Candidate<P>>}
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(P)]
pub struct Platform<P:Primitives,B,C>{
    pub base:i::Setup<B,C>,pub coins:Seq<Bytes>,
    pub observe:spec_fn(Seq<Notice>,Map<nat,Bytes>,Map<nat,Seq<g::PrivateReply>>)->a::Observer,
    pub designate:spec_fn(Seq<Notice>,g::HostHistory<a::Event>,Bytes,nat)->d::Role,
    // A provisioner can use only this candidate's coins and the earlier public view.
    pub begin:spec_fn(Address,Bytes,Seq<Notice>,g::HostHistory<a::Event>,Bytes)->Open<P>,
    pub respond:spec_fn(Address,Bytes,Seq<Notice>,g::HostHistory<a::Event>,Bytes,Bytes)->Frame,
}
pub enum Entry{Install(Address,nat,a::Config),Round(g::Round<a::Event>)}
pub struct State<B,C>{pub active:a::Config,pub app:i::State<B,C>,pub roles:Seq<d::Role>,pub notes:Seq<Notice>,pub log:Seq<Entry>}
pub open spec fn initial<P:Primitives,B,C>(p:Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>)->State<B,C>{
    State{active:p.base.config,app:i::initial(p.base,q,b,tape),roles:seq![],notes:seq![],log:seq![]}
}
pub open spec fn setup<P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>)->i::Setup<B,C>{
    i::Setup{config:s.active,observer:(p.observe)(s.notes,s.app.actor.1.saved,s.app.actor.1.inbox),..p.base}
}
pub open spec fn honest<B,C>(s:State<B,C>,j:nat)->bool{j<s.roles.len() && s.roles[j as int] is Honest}
pub open spec fn corrupt<B,C>(s:State<B,C>,j:nat)->bool{j<s.roles.len() && s.roles[j as int] is Corrupt}
pub enum Task{Mark(nat,d::Role),OrdinaryStart(nat),OrdinaryResponse(nat,bool),Application(i::Plan)}
pub open spec fn task<P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,input:Bytes,signal:Bytes,act:timed::Action<a::Command>)->Task{
    let z=setup(p,s);let j=s.app.seats.len();
    if act matches timed::Action::Ordinary(schedule::Action::NextLaunch){
        if j==s.roles.len(){Task::Mark(j,(p.designate)(s.notes,g::host_history(s.app.history),signal,j))}
        else if corrupt(s,j){Task::OrdinaryStart(j)}else{Task::Application(i::Plan::Launch(j))}
    }else{
        let plan=i::plan(z,s.app,input,act);
        match plan{
            i::Plan::Request(k,_,_) if !honest(s,k)=>Task::Application(i::Plan::Show),
            i::Plan::Response(k,_) if !honest(s,k)=>{
                let presented=match (z.route)(i::phases(s.app),g::host_history(s.app.history),act){
                    i::Job::Response(j,f)=>j==k && f.is_some() && f==s.app.seats[k as int].view.traffic.unwrap().0,_=>false};
                Task::OrdinaryResponse(k,presented)
            },
            x=>Task::Application(x),
        }
    }
}
pub open spec fn command(t:Task)->m::Command{
    match t{Task::Application(x)=>i::command(x),_=>m::Command::Local}
}
pub open spec fn marked<B,C>(s:State<B,C>,j:nat,r:d::Role)->State<B,C>{
    State{roles:s.roles.push(r),notes:s.notes.push(Notice::Role(j,r)),..s}
}
pub open spec fn show<D:Hash,P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,input:Bytes,signal:Bytes,act:timed::Action<a::Command>)->State<B,C>{
    let u=i::visible::<D,B,C>(setup(p,s),s.app,input,signal,act);
    State{app:u,log:s.log.push(Entry::Round(u.history.last())),..s}
}
// Rebase only the selected native registration. Existing actors retain the actual state reached so far.
pub open spec fn adopt(c:a::Config,addr:Address,id:nat,r:a::Config)->a::Config{
    let ctx=c.parties;
    a::Config{recipients:c.recipients.insert(entry::recipient(addr),id),
        parties:mix::Context{initial:ctx.initial.insert(id,r.parties.initial[id]),corrupt:ctx.corrupt.insert(id,r.parties.corrupt[id]),..ctx},
        encode:|h:Seq<a::Event>,cmd:a::Command|if cmd.id==id{(r.encode)(h,cmd)}else{(c.encode)(h,cmd)},..c}
}
pub open spec fn put<B,C>(s:State<B,C>,addr:Address,id:nat,r:a::Config)->State<B,C>{
    let active=adopt(s.active,addr,id,r);let bytes=r.parties.initial[id];let u=s.app;let l=u.actor.1;
    State{active,app:i::State{actor:(u.actor.0,a::Local{saved:l.saved.insert(id,bytes),..l}),..u},
        log:s.log.push(Entry::Install(addr,id,r)),..s}
}
pub open spec fn request<P:Primitives>(r:reg::Enrollment<P>)->Bytes{
    let c=r.seat().channel();confined_boundary::packet_game::packet_frame(P::seal_model(c.send_key(),0,seq![],c.sent()[0]))
}
pub open spec fn history_matches<P:Primitives>(h:History,r:reg::Enrollment<P>)->bool{
    let t=r.seat().channel().transcript();
    t.len()==2 && h.first==Some(confined_boundary::effects::frame(t[0])) && h.second==Some(confined_boundary::effects::frame(t[1]))
}
pub open spec fn fits<P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,idx:nat,c:Candidate<P>)->bool{
    let a=p.base.idx[idx as int];let r=c.member.registration();
    &&& idx<p.base.idx.len() && c.member.addr()==a && a.socket==idx && r.owner()==idx && r.eligible()
    &&& r.seat().channel().sent().len()==1 && r.config().parties.initial.contains_key(idx) && r.config().parties.corrupt.contains_key(idx)
    &&& entry::available(s.active,s.app.actor.1,a,idx) && entry::vacant(setup(p,s),s.app,a)
}
pub open spec fn ordinary<P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,idx:nat,signal:Bytes)->State<B,C>{
    let addr=p.base.idx[idx as int];let coin=p.coins[idx as int];let o=(p.begin)(addr,coin,s.notes,g::host_history(s.app.history),signal);
    match o.accepted{
        Some(c) if fits(p,s,idx,c) && history_matches(o.handshake,c.member.registration())=>{
            let n=put(s,addr,idx,c.member.registration().config());let u=i::opened(n.app,o.handshake,true);
            State{app:i::sent_request(u,idx,Some(request(c.member.registration())),None),notes:n.notes.push(Notice::CorruptStart(idx,coin,true)),..n}
        },
        _=>State{app:i::opened(s.app,o.handshake,false),notes:s.notes.push(Notice::CorruptStart(idx,coin,false)),..s},
    }
}
pub open spec fn response<P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,idx:nat,signal:Bytes,permit:bool)->State<B,C>{
    let req=s.app.seats[idx as int].view.traffic.unwrap().0.unwrap();
    let frame=if permit{(p.respond)(p.base.idx[idx as int],p.coins[idx as int],s.notes,g::host_history(s.app.history),signal,req)}else{None};
    State{app:i::sent_response(setup(p,s),s.app,idx,frame,None),..s}
}
pub open spec fn receive<D:Hash,P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,e:m::Event)->State<B,C>{
    match i::turn(setup(p,s),s.app){None=>s,Some((input,signal,act))=>match(task(p,s,input,signal,act),e){
        (Task::Mark(j,r),m::Event::Local)=>marked(s,j,r),
        (Task::OrdinaryStart(j),m::Event::Local)=>show::<D,_,_,_>(p,ordinary(p,s,j,signal),input,signal,act),
        (Task::OrdinaryResponse(j,ok),m::Event::Local)=>response(p,s,j,signal,ok),
        (Task::Application(i::Plan::Launch(j)),m::Event::Launched(k,h,ok)) if j==k=>
            show::<D,_,_,_>(p,State{app:i::opened(s.app,h,ok),..s},input,signal,act),
        (Task::Application(i::Plan::Request(j,_,r)),m::Event::Sent(k,m::Direction::Request,f)) if j==k=>
            State{app:i::sent_request(s.app,j,f,r),..s},
        (Task::Application(i::Plan::Response(j,r)),m::Event::Sent(k,m::Direction::Response,f)) if j==k=>
            State{app:i::sent_response(setup(p,s),s.app,j,f,r),..s},
        (Task::Application(i::Plan::Show),m::Event::Local)=>show::<D,_,_,_>(p,s,input,signal,act),
        _=>s
    }}
}
pub open spec fn driver<D:Hash,P:Primitives,B,C>(p:Platform<P,B,C>)->m::Driver<State<B,C>>{
    m::Driver{choose:|s:State<B,C>|match i::turn(setup(p,s),s.app){None=>None,Some((b,t,a))=>Some(command(task(p,s,b,t,a)))},
        receive:|s:State<B,C>,e:m::Event|receive::<D,_,_,_>(p,s,e),
        vote:|s:State<B,C>|(setup(p,s).observer.vote)(s.app.history,s.app.actor.1.saved,s.app.actor.1.inbox).0}
}
pub type Replay=(a::Config,a::Local,a::Full);
pub open spec fn fold(init:a::Config,log:Seq<Entry>)->Replay decreases log.len(){
    if log.len()==0{(init,a::initial(init),seq![])}else{
        let(c,l,h)=fold(init,log.drop_last());
        match log.last(){Entry::Install(addr,id,r)=>(adopt(c,addr,id,r),a::Local{saved:l.saved.insert(id,r.parties.initial[id]),..l},h),
            Entry::Round(row)=>(c,a::next(c,l,row),h.push(row))}
    }
}
pub open spec fn current<B,C>(base:a::Config,s:State<B,C>)->bool{
    fold(base,s.log)==(s.active,s.app.actor.1,s.app.history)
}
pub proof fn current_put<B,C>(base:a::Config,s:State<B,C>,addr:Address,id:nat,r:a::Config)
    requires current(base,s),ensures current(base,put(s,addr,id,r)),
{
    let n=put(s,addr,id,r);assert(n.log.drop_last() =~= s.log);
}
pub proof fn current_show<D:Hash,P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,input:Bytes,signal:Bytes,act:timed::Action<a::Command>)
    requires current(p.base.config,s),ensures current(p.base.config,show::<D,_,_,_>(p,s,input,signal,act)),
{
    let z=setup(p,s);let u=s.app;let c=s.active;let b=(z.ports)(i::views(u),i::phases(u));
    let state=i::core(z,u);let actor=u.actor;let core=conf::source_world::<D>();let mem=|x:app::State|ideal::project(x.2);
    let coin=((),u.tape[0]);let n=show::<D,_,_,_>(p,s,input,signal,act);assert(n.log.drop_last() =~= s.log);
    match act{
        timed::Action::Begin(k)=>a::delegated(c,b,core,mem,state,actor,timed::Mode::Begin,k,input,coin,true),
        timed::Action::Poll(k)=>a::delegated(c,b,core,mem,state,actor,timed::Mode::Poll,k,input,coin,true),
        timed::Action::Ordinary(schedule::Action::Read(q)) if wire::query(mem(state),q).is_some()=>a::noted(c,b,state,actor,timed::Visible::Denied,seq![]),
        timed::Action::Ordinary(x)=>{let(n,p,r)=core(state,input,x,());a::noted(c,b,n,actor,timed::Visible::Ordinary(p),r);},
        timed::Action::Extra(x)=>{let(l,p)=a::invoke(c,actor.1,x);assert(a::command(p)==x);a::noted(c,b,state,(actor.0,l),timed::Visible::Extra(p),seq![]);},
        timed::Action::Halt=>a::noted(c,b,state,actor,timed::Visible::Halt,seq![]),
    }
}
pub proof fn current_receive<D:Hash,P:Primitives,B,C>(p:Platform<P,B,C>,s:State<B,C>,e:m::Event)
    requires current(p.base.config,s),ensures current(p.base.config,receive::<D,_,_,_>(p,s,e)),
{
    if let Some((b,t,a))=i::turn(setup(p,s),s.app){match (task(p,s,b,t,a),e){
        (Task::OrdinaryStart(j),m::Event::Local)=>{
            let addr=p.base.idx[j as int];let coin=p.coins[j as int];
            let o=(p.begin)(addr,coin,s.notes,g::host_history(s.app.history),t);
            if let Some(c)=o.accepted{if fits(p,s,j,c) && history_matches(o.handshake,c.member.registration()){
                current_put(p.base.config,s,addr,j,c.member.registration().config());
            }}
            current_show::<D,_,_,_>(p,ordinary(p,s,j,t),b,t,a);
        },
        (Task::Application(i::Plan::Launch(j)),m::Event::Launched(k,h,ok)) if j==k=>
            current_show::<D,_,_,_>(p,State{app:i::opened(s.app,h,ok),..s},b,t,a),
        (Task::Application(i::Plan::Show),m::Event::Local)=>current_show::<D,_,_,_>(p,s,b,t,a),
        _=>{}
    }}
}
pub proof fn replayed<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,n:nat)
    requires current(p.base.config,st.local),
    ensures current(p.base.config,m::run(cs,driver::<D,_,_,_>(p),st,n)),decreases n,
{
    if n>0 {let drv=driver::<D,_,_,_>(p);if let Some(cmd)=(drv.choose)(st.local){
        assert forall|e:m::Event|current(p.base.config,#[trigger] receive::<D,_,_,_>(p,st.local,e)) by{current_receive::<D,_,_,_>(p,st.local,e);}
        match cmd{m::Command::Launch(_)=>{},m::Command::Submit(_,_,_)=>{},m::Command::Local=>{}}
        replayed::<D,_,_,_>(cs,p,m::step(cs,drv,st,cmd),(n-1) as nat);
    }}
}
pub open spec fn aligned<B,C>(cs:Seq<m::Channel>,st:m::State<State<B,C>>)->bool{
    let s=st.local;let n=s.app.seats.len();
    &&& st.phases.len()==cs.len() && n<=s.roles.len()<=n+1 && s.roles.len()<=cs.len()
    &&& forall|j:int|0<=j<cs.len() ==> #[trigger] st.phases[j]==
        if j<n && honest(s,j as nat){s.app.seats[j].phase}else{m::Phase::Waiting}
}
pub open spec fn direct<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,s:State<B,C>,b:Bytes,t:Bytes,a:timed::Action<a::Command>)->State<B,C>{
    match task(p,s,b,t,a){
        Task::Mark(j,r)=>marked(s,j,r),
        Task::OrdinaryStart(j)=>show::<D,_,_,_>(p,ordinary(p,s,j,t),b,t,a),
        Task::OrdinaryResponse(j,ok)=>response(p,s,j,t,ok),
        Task::Application(plan)=>match plan{
            i::Plan::Launch(j)=>{let c=cs[j as int].state;show::<D,_,_,_>(p,State{app:i::opened(s.app,c.history,c.keys.is_some()),..s},b,t,a)},
            i::Plan::Request(j,op,req)=>State{app:i::sent_request(s.app,j,m::seal(cs[j as int],m::Direction::Request,op),req),..s},
            i::Plan::Response(j,r)=>State{app:i::sent_response(setup(p,s),s.app,j,m::seal(cs[j as int],m::Direction::Response,match r{Some(x)=>Some(x.operand),None=>None}),r),..s},
            i::Plan::Show=>show::<D,_,_,_>(p,s,b,t,a),
        }
    }
}
pub proof fn step<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,b:Bytes,t:Bytes,a:timed::Action<a::Command>)
    requires aligned(cs,st),cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),i::turn(setup(p,st.local),st.local.app)==Some((b,t,a)),
    ensures ({let plan=task(p,st.local,b,t,a);let cmd=command(plan);let n=m::step(cs,driver::<D,_,_,_>(p),st,cmd);
        &&& aligned(cs,n) && n.local==direct::<D,_,_,_>(cs,p,st.local,b,t,a)
        &&& match cmd{m::Command::Launch(j)|m::Command::Submit(j,_,_)=>honest(st.local,j),m::Command::Local=>true}
    }),
{
    let s=st.local;let z=setup(p,s);
    match task(p,s,b,t,a){
        Task::Mark(j,_)=>{assert(j==s.roles.len() && j<cs.len());},
        Task::OrdinaryStart(j)=>{assert(j==s.app.seats.len() && corrupt(s,j));},
        Task::OrdinaryResponse(j,_)=>{assert(corrupt(s,j));},
        Task::Application(plan)=>match plan{
            i::Plan::Launch(j)=>{assert(honest(s,j) && st.phases[j as int] is Waiting);},
            i::Plan::Request(j,_,_)=>{assert(honest(s,j) && st.phases[j as int] is Request);},
            i::Plan::Response(j,_)=>{assert(honest(s,j) && st.phases[j as int] is Response);},_=>{}
        }
    }
}
pub open spec fn run<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,s:State<B,C>,fuel:nat)->State<B,C> decreases fuel{
    if fuel==0{s}else{match i::turn(setup(p,s),s.app){None=>s,Some((b,t,a))=>run::<D,_,_,_>(cs,p,direct::<D,_,_,_>(cs,p,s,b,t,a),(fuel-1) as nat)}}
}
pub proof fn same_run<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,n:nat)
    requires aligned(cs,st),cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),
    ensures m::run(cs,driver::<D,_,_,_>(p),st,n)==run::<D,_,_,_>(cs,p,st.local,n),decreases n,
{
    if n>0{if let Some((b,t,a))=i::turn(setup(p,st.local),st.local.app){
        let drv=driver::<D,_,_,_>(p);let cmd=command(task(p,st.local,b,t,a));
        step::<D,_,_,_>(cs,p,st,b,t,a);same_run::<D,_,_,_>(cs,p,m::step(cs,drv,st,cmd),(n-1) as nat);
    }}
}
pub proof fn dormant<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,ds:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,j:nat,n:nat)
    requires d::other(cs,ds,j),corrupt(st.local,j),aligned(cs,st),cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),
    ensures m::run(cs,driver::<D,_,_,_>(p),st,n)==m::run(ds,driver::<D,_,_,_>(p),st,n),decreases n,
{
    if n>0 {if let Some((b,t,a))=i::turn(setup(p,st.local),st.local.app){
        let s=st.local;let drv=driver::<D,_,_,_>(p);let job=task(p,s,b,t,a);let cmd=command(job);let next=m::step(cs,drv,st,cmd);
        step::<D,_,_,_>(cs,p,st,b,t,a);
        match cmd{m::Command::Launch(k)=>{assert(k!=j);},m::Command::Submit(k,_,_)=>{assert(k!=j);},m::Command::Local=>{}}
        assert(next==m::step(ds,drv,st,cmd));
        match job{Task::Mark(_,_)=>{},Task::OrdinaryStart(_)=>{},Task::OrdinaryResponse(_,_)=>{},Task::Application(_)=>{}}
        assert(corrupt(next.local,j));dormant::<D,_,_,_>(cs,ds,p,next,j,(n-1) as nat);
    }}
}
pub open spec fn before<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,j:nat,n:nat)->(m::State<State<B,C>>,nat) decreases n{
    if n==0 || j<st.local.roles.len(){(st,n)}else{
        let drv=driver::<D,_,_,_>(p);match (drv.choose)(st.local){None=>(st,n),Some(cmd)=>before::<D,_,_,_>(cs,p,m::step(cs,drv,st,cmd),j,(n-1) as nat)}
    }
}
pub proof fn resume<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,j:nat,n:nat)
    ensures ({let(c,left)=before::<D,_,_,_>(cs,p,st,j,n);let drv=driver::<D,_,_,_>(p);
        m::run(cs,drv,st,n)==m::run(cs,drv,c,left)}),decreases n,
{
    if n>0 && j>=st.local.roles.len(){let drv=driver::<D,_,_,_>(p);if let Some(cmd)=(drv.choose)(st.local){
        resume::<D,_,_,_>(cs,p,m::step(cs,drv,st,cmd),j,(n-1) as nat);
    }}
}
pub proof fn independent<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,ds:Seq<m::Channel>,p:Platform<P,B,C>,coins:Seq<Bytes>,st:m::State<State<B,C>>,j:nat,n:nat)
    requires aligned(cs,st),cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),d::other(cs,ds,j),d::other(p.coins,coins,j),
    ensures before::<D,_,_,_>(cs,p,st,j,n)==before::<D,_,_,_>(ds,Platform{coins,..p},st,j,n),decreases n,
{
    if n>0 && j>=st.local.roles.len(){let q=Platform{coins,..p};let s=st.local;
        if let Some((b,t,a))=i::turn(setup(p,s),s.app){
            let cmd=command(task(p,s,b,t,a));let drv=driver::<D,_,_,_>(p);
            step::<D,_,_,_>(cs,p,st,b,t,a);step::<D,_,_,_>(ds,q,st,b,t,a);
            match task(p,s,b,t,a){
                Task::OrdinaryStart(k)=>{assert(k!=j);},Task::OrdinaryResponse(k,_)=>{assert(k!=j);},
                Task::Application(i::Plan::Launch(k))|Task::Application(i::Plan::Request(k,_,_))|Task::Application(i::Plan::Response(k,_))=>{assert(k!=j);},_=>{}
            }
            let next=m::step(cs,drv,st,cmd);assert(next==m::step(ds,driver::<D,_,_,_>(q),st,cmd));
            independent::<D,_,_,_>(cs,ds,p,coins,next,j,(n-1) as nat);
        }
    }
}
pub open spec fn table<B,C>(s:State<B,C>,size:nat)->Seq<m::Phase>{
    Seq::new(size,|j:int|if j<s.app.seats.len(){s.app.seats[j].phase}else{m::Phase::Waiting})
}
pub open spec fn remaining<B,C>(s:State<B,C>,size:nat)->nat{
    (size-s.roles.len()) as nat+i::slots(table(s,size))+s.app.tape.len()
}
pub proof fn progress<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,b:Bytes,t:Bytes,a:timed::Action<a::Command>)
    requires aligned(cs,st),cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),i::turn(setup(p,st.local),st.local.app)==Some((b,t,a)),
    ensures remaining(direct::<D,_,_,_>(cs,p,st.local,b,t,a),cs.len())<remaining(st.local,cs.len()),
{
    let s=st.local;let n=direct::<D,_,_,_>(cs,p,s,b,t,a);let len=cs.len();let old=table(s,len);let next=table(n,len);
    match task(p,s,b,t,a){
        Task::Mark(_,_)|Task::Application(i::Plan::Show)=>{assert(old =~= next);},
        Task::OrdinaryStart(j)|Task::Application(i::Plan::Launch(j))=>{
            assert(j<len && old[j as int] is Waiting);
            assert(old.update(j as int,next[j as int]) =~= next);i::slot_update(old,j as int,next[j as int]);
            assert(i::remaining(next[j as int])<=2);
        },
        Task::OrdinaryResponse(j,_)|Task::Application(i::Plan::Response(j,_))=>{
            assert(old[j as int] is Response);assert(next[j as int] is Ended);assert(old.update(j as int,m::Phase::Ended) =~= next);i::slot_update(old,j as int,m::Phase::Ended);
        },
        Task::Application(i::Plan::Request(j,_,_))=>{
            assert(old[j as int] is Request);assert(old.update(j as int,m::Phase::Response) =~= next);i::slot_update(old,j as int,m::Phase::Response);
        }
    }
}
pub proof fn terminated<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,st:m::State<State<B,C>>,n:nat)
    requires aligned(cs,st),cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),n>=remaining(st.local,cs.len()),
    ensures ({let v=m::run(cs,driver::<D,_,_,_>(p),st,n);i::turn(setup(p,v),v.app).is_none()}),decreases n,
{
    if let Some((b,t,a))=i::turn(setup(p,st.local),st.local.app){
        step::<D,_,_,_>(cs,p,st,b,t,a);progress::<D,_,_,_>(cs,p,st,b,t,a);let cmd=command(task(p,st.local,b,t,a));
        terminated::<D,_,_,_>(cs,p,m::step(cs,driver::<D,_,_,_>(p),st,cmd),(n-1) as nat);
    }
}
pub proof fn horizon<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat)
    requires cs.len()==p.base.idx.len(),cs.len()==p.coins.len(),n>=3*cs.len()+tape.len(),
    ensures ({let v=run::<D,_,_,_>(cs,p,initial(p,q,b,tape),n);i::turn(setup(p,v),v.app).is_none()}),
{
    let s=initial(p,q,b,tape);let st=m::initial(s,cs.len());
    assert(table(s,cs.len()) =~= Seq::new(cs.len(),|_:int|m::Phase::Waiting));i::empty_slots(cs.len());
    same_run::<D,_,_,_>(cs,p,st,n);terminated::<D,_,_,_>(cs,p,st,n);
}
}
