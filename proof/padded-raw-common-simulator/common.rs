//! One host, public program and seed law may interact with independently chosen private environments.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{duplex::Frame,traffic,workers as w};
use crate::{actors as a,designation as role,dynamic as x,dynamic_emission as send,emission as e,frame_backend as fb,
    hybrid,ideal_sender as fixed,interleaved as i,joint as g,machine as m,mixed,ordinary,pending,
    raw_driver as r,raw_history as h,schedule,timed,wire_port::Read};
verus! {
pub type Source<P,G>=ordinary::Setup<P,fb::Tickets,fb::Permit,G>;
pub type App<G>=ordinary::State<fb::Tickets,fb::Permit,G>;
pub struct Environment{
    pub env:spec_fn(r::Full)->(Option<(g::Bytes,g::Bytes)>,mixed::Trace),
    pub vote:spec_fn(r::Full,Map<nat,g::Bytes>,Map<nat,Seq<g::PrivateReply>>)->(bool,mixed::Trace),
}
#[verifier::reject_recursive_types(Seed)] #[verifier::reject_recursive_types(G)]
pub struct Program<Seed,G>{
    pub host:spec_fn(Seed,r::Public,g::Bytes)->(h::Choice,mixed::Trace),
    pub designate:spec_fn(Seed,r::Public,g::Bytes,nat)->role::Role,
    pub emit:spec_fn(Seed,r::Public,g::Bytes,e::Action,Seq<send::Move>)->send::Move,
    pub geometry:spec_fn(Seed,r::Public,Read,usize,usize,G)->r::Geometry,
    pub rejected_vote:bool,
}
pub open spec fn connect<Seed,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,z:Environment,service:send::Platform<P>)->Source<P,G>{
    ordinary::Setup{src:service,observer:r::Observer{env:z.env,host:|h,t|(a.host)(seed,h,t),vote:z.vote},
        geometry:|h,k,cut,demand,g|(a.geometry)(seed,h,k,cut,demand,g),rejected_vote:a.rejected_vote}
}
// Reuse the checked single-attempt, publicly designated send/return gates. Only the reached raw
// public history, explicit public signal and program's own prior actions are in these adapters.
pub open spec fn ask<Seed,G>(a:Program<Seed,G>,seed:Seed,history:r::Public,signal:g::Bytes,act:e::Action,own:Seq<send::Move>)->send::Move{
    let policy=send::Policy{host:|_,_,_|act,emit:|_,_,t,act,own|(a.emit)(seed,history,t,act,own)};
    send::decide(policy,|_,_,t,j|(a.designate)(seed,history,t,j),seq![],seq![],signal,act,own)
}
pub open spec fn at_cut<Seed,G>(a:Program<Seed,G>,seed:Seed,history:r::Public,input:g::Bytes,signal:g::Bytes,act:e::Action,own:Seq<send::Move>)->send::Move{
    ask(a,seed,history,signal,act,own)
}
pub proof fn shared<Seed,G>(a:Program<Seed,G>,seed:Seed,l:r::Public,r:r::Public,b:g::Bytes,c:g::Bytes,t:g::Bytes,act:e::Action,own:Seq<send::Move>)
    requires l==r,ensures at_cut(a,seed,l,b,t,act,own)==at_cut(a,seed,r,c,t,act,own),
        (a.host)(seed,l,t)==(a.host)(seed,r,t),
{}
pub struct State<G>{pub app:App<G>,pub own:Seq<send::Move>,pub attempts:e::Attempts}
pub open spec fn platform<P:Primitives,G>(p:Source<P,G>,s:State<G>)->send::State{
    send::State{app:s.app.src,own:s.own,attempts:s.attempts}
}
pub open spec fn wire(es:e::Epochs,mv:send::Move)->Frame{fixed::packet(es,send::arm(mv))}
pub open spec fn journal(es:e::Epochs,mv:send::Move,prior:e::Attempts)->e::Attempts{
    match send::arm(mv){Some(c)=>prior.push((c,wire(es,mv))),None=>prior}
}
pub proof fn attempt(es:e::Epochs,mv:send::Move,prior:e::Attempts)
    ensures send::arm(mv) matches Some(c) ==> journal(es,mv,prior)==prior.push((c,fixed::emit(es,c))),
{}
pub open spec fn emit<D:Hash,P:Primitives,G>(es:e::Epochs,p:Source<P,G>,s:State<G>,q:ordinary::Turn,mv:send::Move)->State<G>{
    let app=s.app;let n=send::apply::<D,_>(es,p.src,platform(p,s),q.input,q.signal,q.act,mv);
    let u=n.app.app;let bank=app.bank;
    let next=match mv{
        send::Move::Mark(_,_)=>ordinary::State{src:n.app,held:Some(q),..app},
        send::Move::Send(call,on)=>{
            let ph=match call.flow{fixed::Flow::Request=>3u8,fixed::Flow::Response=>4u8};
            ordinary::State{src:n.app,held:Some(q),bank:bank.insert((call.socket,ph),wire(es,mv)),..app}
        },
        send::Move::Return(j,_)=>{let slot=if j<u.seats.len(){match u.seats[j as int].view.traffic{Some(v)=>v.1,None=>None}}else{None};
            ordinary::State{src:n.app,held:Some(q),bank:bank.insert((j,4),slot),..app}},
        _=>{
            // Opening/Show gets the actually returned application row from its original functionality.
            // A missing row is a separate explicit unsupported disposition.
            if u.history.len()!=app.src.app.history.len()+1{ordinary::fault(app)}else{
                let row=u.history.last();let b=match mv{
                    send::Move::Honest(j)=>r::published(bank,m::Event::Launched(j,es[j as int].history,es[j as int].keys.is_some())),
                    send::Move::Ordinary(j)=>{let v=u.seats[j as int].view;bank.insert((j,1),v.history.first).insert((j,2),v.history.second)
                        .insert((j,3),match v.traffic{Some(pair)=>pair.0,None=>None})},_=>bank};
                ordinary::State{src:n.app,history:app.history.push(h::ordinary(q.signal,row.public,row.private)),bank:b,held:None,tape:app.tape.skip(1),..app}
            }
        }
    };State{app:next,own:s.own.push(mv),attempts:journal(es,mv,s.attempts)}
}
pub open spec fn step<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,es:e::Epochs,p:Source<P,G>,s:State<G>)->State<G>{
    match ordinary::choice(p,s.app){
        None=>s,
        Some((b,t,h::Choice::Original(act)))=>{let pubh=r::public(g::host_history(s.app.history));
            let mv=at_cut(a,seed,pubh,b,t,act,s.own);emit::<D,_,_>(es,p,s,ordinary::Turn{input:b,signal:t,act},mv)},
        Some(_)=>State{app:ordinary::take::<D,_,_,_,_>(p,s.app,m::Event::Local),..s},
    }
}
pub open spec fn run<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,es:e::Epochs,p:Source<P,G>,s:State<G>,n:nat)->State<G> decreases n{
    if n==0 || ordinary::choice(p,s.app).is_none(){s}else{run::<_,D,_,_>(a,seed,es,p,step::<_,D,_,_>(a,seed,es,p,s),(n-1) as nat)}
}
pub open spec fn vote<P:Primitives,G>(p:Source<P,G>,s:State<G>)->bool{ordinary::vote(p,s.app)}
// The first divergent reached cut compares against the lawful alternate packet machine, including
// unsupported dispositions and protected state. No mismatch test is consulted by the simulator.
pub enum Cause{Control,Source}
pub struct First{pub cut:nat,pub cause:Cause}
pub open spec fn first<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,cs:Seq<m::Channel>,p:Source<P,G>,
    st:m::State<App<G>>,s:State<G>,n:nat,cut:nat)->Option<First> decreases n {
    if n==0{None}else{
        let es=fixed::retained_epochs(cs);let drv=ordinary::driver::<D,_,_,_,_>(p);match ((drv.choose)(st.local),ordinary::choice(p,s.app)){
            (None,None)=>None,(Some(cmd),Some((b,t,choice)))=>{
                let bad=match choice{h::Choice::Original(act)=>at_cut(a,seed,r::public(g::host_history(s.app.history)),b,t,act,s.own)
                    !=send::expected(st.local.src,x::task(p.src,st.local.src,b,t,act)),_=>false};
                if bad{Some(First{cut,cause:Cause::Control})}else{
                    let left=m::step(cs,drv,st,cmd);let right=step::<_,D,_,_>(a,seed,es,p,s);
                    if left.local!=right.app{Some(First{cut,cause:Cause::Source})}else{first::<_,D,_,_>(a,seed,cs,p,left,right,(n-1) as nat,cut+1)}
                }
            },_=>Some(First{cut,cause:Cause::Source})
        }
    }
}
pub proof fn coupled<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,cs:Seq<m::Channel>,p:Source<P,G>,
    st:m::State<App<G>>,s:State<G>,n:nat,cut:nat)
    requires st.local==s.app,
    ensures ({
        let f=first::<_,D,_,_>(a,seed,cs,p,st,s,n,cut);let left=m::run(cs,ordinary::driver::<D,_,_,_,_>(p),st,n);
        let right=run::<_,D,_,_>(a,seed,fixed::retained_epochs(cs),p,s,n);
        &&& f.is_none() ==> left==right.app && ordinary::vote(p,left)==vote(p,right)
        &&& f matches Some(v) ==> cut<=v.cut<cut+n
    }),decreases n,
{
    if n>0{
        let drv=ordinary::driver::<D,_,_,_,_>(p);let es=fixed::retained_epochs(cs);
        if let Some(cmd)=(drv.choose)(st.local){
            let l=m::step(cs,drv,st,cmd);let r=step::<_,D,_,_>(a,seed,es,p,s);
            if l.local==r.app{coupled::<_,D,_,_>(a,seed,cs,p,l,r,(n-1) as nat,cut+1);}
        }
    }
}
}
verus! {
// The installed public program reconstructs its entire call journal from reached byte views
// and the environment's explicitly sent signals. Each run supplies its own views and votes.
pub struct Stimulus{pub history:r::Public,pub signal:g::Bytes}
pub open spec fn record<G>(s:State<G>,t:g::Bytes)->Stimulus{Stimulus{history:r::public(g::host_history(s.app.history)),signal:t}}
pub open spec fn stimuli<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,es:e::Epochs,p:Source<P,G>,s:State<G>,n:nat)->Seq<Stimulus>
    decreases n,
{
    if n==0{seq![]}else{match ordinary::choice(p,s.app){None=>seq![],Some((_,t,_))=>
        seq![record(s,t)]+stimuli::<_,D,_,_>(a,seed,es,p,step::<_,D,_,_>(a,seed,es,p,s),(n-1) as nat)}}
}
pub open spec fn replay<Seed,G>(a:Program<Seed,G>,seed:Seed,own:Seq<send::Move>,input:Seq<Stimulus>)->Seq<send::Move>
    decreases input.len(),
{
    if input.len()==0{own}else{let h=input[0];let next=match (a.host)(seed,h.history,h.signal).0{
        h::Choice::Original(act)=>own.push(ask(a,seed,h.history,h.signal,act,own)),_=>own};
        replay(a,seed,next,input.skip(1))}
}
pub proof fn logged<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,z:Environment,resource:send::Platform<P>,es:e::Epochs,s:State<G>,n:nat)
    requires ordinary::coherent(connect(a,seed,z,resource),s.app),
    ensures ({let p=connect(a,seed,z,resource);let end=run::<_,D,_,_>(a,seed,es,p,s,n);
        end.own==replay(a,seed,s.own,stimuli::<_,D,_,_>(a,seed,es,p,s,n)) && ordinary::coherent(p,end.app)}),
    decreases n,
{
    let p=connect(a,seed,z,resource);
    if n>0{if let Some((b,t,choice))=ordinary::choice(p,s.app){
        let u=record(s,t);let next=step::<_,D,_,_>(a,seed,es,p,s);
        assert(h::turn(r::lift(p.observer),s.app.history).0==Some((b,t,choice)));
        assert((a.host)(seed,u.history,u.signal).0==choice);
        match choice{h::Choice::Original(act)=>{let q=ordinary::Turn{input:b,signal:t,act};
            let mv=ask(a,seed,u.history,t,act,s.own);
            assert(next.own==s.own.push(mv));match mv{
                send::Move::Mark(_,_) | send::Move::Send(_,_) | send::Move::Return(_,_)=>{
                    assert(next.app.history==s.app.history && next.app.held==Some(q));},_=>{}
            }
        },_=>{assert(next.app.held.is_none());}}
        assert(ordinary::coherent(p,next.app));
        let tail=stimuli::<_,D,_,_>(a,seed,es,p,next,(n-1) as nat);let rows=stimuli::<_,D,_,_>(a,seed,es,p,s,n);
        assert(rows[0]==u && rows.skip(1) =~= tail);
        logged::<_,D,_,_>(a,seed,z,resource,es,next,(n-1) as nat);
    }}
}
pub proof fn environments<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,z:Environment,y:Environment,
    service:send::Platform<P>,other:send::Platform<P>,es:e::Epochs,fs:e::Epochs,s:State<G>,v:State<G>,n:nat,m:nat)
    requires s.own==v.own,ordinary::coherent(connect(a,seed,z,service),s.app),ordinary::coherent(connect(a,seed,y,other),v.app),
        stimuli::<_,D,_,_>(a,seed,es,connect(a,seed,z,service),s,n)==stimuli::<_,D,_,_>(a,seed,fs,connect(a,seed,y,other),v,m),
    ensures run::<_,D,_,_>(a,seed,es,connect(a,seed,z,service),s,n).own==run::<_,D,_,_>(a,seed,fs,connect(a,seed,y,other),v,m).own,
{logged::<_,D,_,_>(a,seed,z,service,es,s,n);logged::<_,D,_,_>(a,seed,y,other,fs,v,m);}
pub proof fn matched<Seed,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,cs:Seq<m::Channel>,p:Source<P,G>,
    st:m::State<App<G>>,s:State<G>,q:ordinary::Turn)
    requires st.local==s.app,ordinary::choice(p,s.app)==Some((q.input,q.signal,h::Choice::Original(q.act))),ordinary::admissible(p,s.app,q),
        x::aligned(cs,m::State{local:s.app.src,phases:st.phases}),send::keyed(cs,st.phases),
        cs.len()==p.src.base.idx.len(),cs.len()==p.src.coins.len(),forall|j:int|0<=j<cs.len() ==> !(#[trigger] cs[j]).bit,
        ask(a,seed,record(s,q.signal).history,q.signal,q.act,s.own)==send::expected(s.app.src,x::task(p.src,s.app.src,q.input,q.signal,q.act)),
    ensures ({let drv=ordinary::driver::<D,_,_,_,_>(p);let n=m::step(cs,drv,st,(drv.choose)(st.local).unwrap());
        step::<_,D,_,_>(a,seed,fixed::retained_epochs(cs),p,s).app==n.local}),
{
    let u=s.app.src;let z=x::setup(p.src,u);let b=q.input;let t=q.signal;let act=q.act;
    let es=fixed::retained_epochs(cs);let task=x::task(p.src,u,b,t,act);let mv=send::expected(u,task);
    let drv=ordinary::driver::<D,_,_,_,_>(p);let n=m::step(cs,drv,st,x::command(task)).local;
    ordinary::reached::<D,_,_,_,_>(cs,p,st,q);
    match task{
        x::Task::Mark(_,_)=>{},x::Task::OrdinaryStart(j)=>{assert(j==u.app.seats.len() && j<cs.len());},
        x::Task::OrdinaryResponse(j,ok)=>{assert(x::corrupt(u,j) && j<u.app.seats.len() && u.app.seats[j as int].phase is Response);
            if ok{assert(u.app.seats[j as int].view.traffic.unwrap().0.is_some());}},
        x::Task::Application(i::Plan::Launch(j))=>{assert(j==u.app.seats.len() && j<cs.len() && st.phases[j as int] is Waiting);
            assert(es[j as int]==cs[j as int].state);},
        x::Task::Application(i::Plan::Request(j,op,r))=>{
            assert(j<u.app.seats.len() && x::honest(u,j) && st.phases[j as int] is Request);
            assert(es[j as int]==cs[j as int].state && es[j as int].keys.is_some() && !cs[j as int].bit);
            match op{None=>{assert(r.is_none());},Some(v)=>{assert(r.is_some());i::request_at_cut(z,u.app,b,act,j,v,r.unwrap());
                assert(v.operand(false)==fixed::operand(fixed::Flow::Request));}}
            assert(wire(es,mv)==m::seal(cs[j as int],m::Direction::Request,op));
        },
        x::Task::Application(i::Plan::Response(j,r))=>{
            assert(j<u.app.seats.len() && x::honest(u,j) && st.phases[j as int] is Response);
            assert(es[j as int]==cs[j as int].state && es[j as int].keys.is_some() && !cs[j as int].bit);
            if let Some(v)=r{i::protected_admission(z,u.app,b,act,j,v);assert(v.operand.operand(false)==fixed::operand(fixed::Flow::Response));}
        },x::Task::Application(i::Plan::Show)=>{}
    }
}
}
verus! {
// A simple installed actuator reads only a three-byte public signal: [direction, socket, on].
// Its result still goes through decide's registration, order and one-use checks.
pub open spec fn signaled(signal:g::Bytes)->send::Move{
    if signal.len()!=3 || signal[2]>1{send::Move::Public}else{
        let j=signal[1] as nat;let yes=signal[2]==1;
        if signal[0]==0{send::Move::Send(e::request(j),yes)}else if signal[0]==1{send::Move::Send(e::response(j),yes)}else{send::Move::Public}
    }
}
pub enum Signal{Request(u8,bool),Response(u8,bool),Pass}
pub open spec fn decoded(v:Signal)->send::Move{match v{Signal::Request(j,b)=>send::Move::Send(e::request(j as nat),b),
    Signal::Response(j,b)=>send::Move::Send(e::response(j as nat),b),Signal::Pass=>send::Move::Public}}
pub fn decode(signal:&[u8])->(v:Signal)
    ensures decoded(v)==signaled(signal@),
{
    if signal.len()!=3 || signal[2]>1{Signal::Pass}else{let j=signal[1];let on=signal[2]==1;match signal[0]{
        0=>Signal::Request(j,on),1=>Signal::Response(j,on),_=>Signal::Pass}}
}
pub open spec fn signal_program<Seed,G>(host:spec_fn(Seed,r::Public,g::Bytes)->(h::Choice,mixed::Trace),
    roles:spec_fn(Seed,r::Public,g::Bytes,nat)->role::Role,geometry:spec_fn(Seed,r::Public,Read,usize,usize,G)->r::Geometry)->Program<Seed,G>{
    Program{host,designate:roles,geometry,emit:|_,_,t,_,_|signaled(t),rejected_vote:false}
}
pub proof fn contains_one_charge<Seed,N:roster::noise::Primitives,D:Hash,P:Primitives,G>(a:Program<Seed,G>,seed:Seed,
    roster:hybrid::Roster,u:w::Rows,environment:Environment,service:send::Platform<P>,s:State<G>,n:nat)
    ensures ({let p=connect(a,seed,environment,service);let cs=hybrid::channels::<N>(roster,u,false);let es=fixed::retained_epochs(cs);
        let st=m::initial(s.app,cs.len());let f=first::<_,D,_,_>(a,seed,cs,p,st,s,n,0);
        let source=hybrid::vote(cs,ordinary::driver::<D,_,_,_,_>(p),s.app,n);
        let candidate=w::value(vote(p,run::<_,D,_,_>(a,seed,es,p,s,n)));
        traffic::dist(source,candidate)<=w::value(f.is_some())}),
{
    let p=connect(a,seed,environment,service);let cs=hybrid::channels::<N>(roster,u,false);
    coupled::<_,D,_,_>(a,seed,cs,p,m::initial(s.app,cs.len()),s,n,0);
}
}
verus! {
// The externally installed adversary selects the program and the complete law of its coins.
// The environment is an argument only to an execution that uses that installed pair.
#[verifier::reject_recursive_types(A)] #[verifier::reject_recursive_types(Seed)] #[verifier::reject_recursive_types(G)]
pub struct Installation<A,Seed,G>{pub code:spec_fn(A)->Program<Seed,G>,pub coins:spec_fn(A)->role::Law<Seed>}
pub struct Trial<G>{pub epochs:e::Epochs,pub state:State<G>,pub fuel:nat}
pub open spec fn decisions<A,Seed,D:Hash,P:Primitives,G>(install:Installation<A,Seed,G>,adversary:A,z:Environment,service:send::Platform<P>,
    trial:spec_fn(Seed)->Trial<G>,test:spec_fn(Seq<send::Move>)->bool)->nat{
    let a=(install.code)(adversary);role::sum((install.coins)(adversary),|seed:Seed|{
        let tr=trial(seed);let p=connect(a,seed,z,service);
        w::value(test(run::<_,D,_,_>(a,seed,tr.epochs,p,tr.state,tr.fuel).own))})
}
proof fn marginal<S>(law:role::Law<S>,x:spec_fn(S)->nat,y:spec_fn(S)->nat)
    requires forall|s:S|#[trigger] x(s)==y(s),ensures role::sum(law,x)==role::sum(law,y),decreases law.len(),
{if law.len()>0{marginal(law.drop_last(),x,y);}}
pub proof fn installed_law<A,Seed,D:Hash,P:Primitives,G>(install:Installation<A,Seed,G>,adversary:A,z:Environment,y:Environment,
    resource:send::Platform<P>,other:send::Platform<P>,left:spec_fn(Seed)->Trial<G>,right:spec_fn(Seed)->Trial<G>,test:spec_fn(Seq<send::Move>)->bool)
    requires forall|seed:Seed|{let a=(install.code)(adversary);let l=#[trigger] left(seed);let r=right(seed);
        l.state.own==r.state.own && ordinary::coherent(connect(a,seed,z,resource),l.state.app) &&
        ordinary::coherent(connect(a,seed,y,other),r.state.app) &&
        stimuli::<_,D,_,_>(a,seed,l.epochs,connect(a,seed,z,resource),l.state,l.fuel)==
        stimuli::<_,D,_,_>(a,seed,r.epochs,connect(a,seed,y,other),r.state,r.fuel)},
    ensures decisions::<_,_,D,_,_>(install,adversary,z,resource,left,test)==decisions::<_,_,D,_,_>(install,adversary,y,other,right,test),
{
    let a=(install.code)(adversary);let x=|seed:Seed|{let tr=left(seed);let p=connect(a,seed,z,resource);
        w::value(test(run::<_,D,_,_>(a,seed,tr.epochs,p,tr.state,tr.fuel).own))};
    let y0=|seed:Seed|{let tr=right(seed);let p=connect(a,seed,y,other);
        w::value(test(run::<_,D,_,_>(a,seed,tr.epochs,p,tr.state,tr.fuel).own))};
    assert forall|seed:Seed|#[trigger] x(seed)==y0(seed) by{let l=left(seed);let r=right(seed);
        environments::<_,D,_,_>(a,seed,z,y,resource,other,l.epochs,r.epochs,l.state,r.state,l.fuel,r.fuel);}
    marginal((install.coins)(adversary),x,y0);
}
}
verus! {
// A fixed protected setup and its reached enrollment/return inputs are separate from the
// simulator's seed. Only the private environment and terminal voter vary through z.
#[verifier::reject_recursive_types(P)] #[verifier::reject_recursive_types(G)]
pub struct Setup<P:Primitives,G>{pub service:send::Platform<P>,pub tickets:Seq<Read>,pub schedule:Seq<r::Tick<(),fb::Permit,G>>,pub fuel:nat}
pub open spec fn fresh<P:Primitives,G>(p:Source<P,G>,s:Setup<P,G>)->State<G>{
    State{app:ordinary::init(p,crate::queue_game::fresh(()),fb::initial(),s.tickets,s.schedule),own:seq![],attempts:seq![]}
}
pub open spec fn session<A,Seed,D:Hash,P:Primitives,G>(install:Installation<A,Seed,G>,host:A,seed:Seed,setup:Setup<P,G>,z:Environment,epochs:e::Epochs)->bool{
    let a=(install.code)(host);let p=connect(a,seed,z,setup.service);
    vote(p,run::<_,D,_,_>(a,seed,epochs,p,fresh(p,setup),setup.fuel))
}
pub open spec fn acceptance<A,Seed,D:Hash,P:Primitives,G>(install:Installation<A,Seed,G>,host:A,setup:Setup<P,G>,z:Environment,epochs:e::Epochs)->nat{
    role::sum((install.coins)(host),|seed:Seed|w::value(session::<_,_,D,_,_>(install,host,seed,setup,z,epochs)))
}
pub proof fn fresh_session<A,Seed,N:roster::noise::Primitives,D:Hash,P:Primitives,G>(install:Installation<A,Seed,G>,host:A,seed:Seed,
    setup:Setup<P,G>,z:Environment,roster:hybrid::Roster,u:w::Rows)
    ensures ({let a=(install.code)(host);let p=connect(a,seed,z,setup.service);let s=fresh(p,setup);
        let cs=hybrid::channels::<N>(roster,u,false);let es=fixed::retained_epochs(cs);let start=m::initial(s.app,cs.len());
        let sim=run::<_,D,_,_>(a,seed,es,p,s,setup.fuel);
        &&& sim.own==replay(a,seed,seq![],stimuli::<_,D,_,_>(a,seed,es,p,s,setup.fuel))
        &&& traffic::dist(hybrid::vote(cs,ordinary::driver::<D,_,_,_,_>(p),s.app,setup.fuel),
            w::value(session::<_,_,D,_,_>(install,host,seed,setup,z,es)))<=w::value(first::<_,D,_,_>(a,seed,cs,p,start,s,setup.fuel,0).is_some())
    }),
{
    let a=(install.code)(host);let p=connect(a,seed,z,setup.service);let s=fresh(p,setup);let cs=hybrid::channels::<N>(roster,u,false);
    logged::<_,D,_,_>(a,seed,z,setup.service,fixed::retained_epochs(cs),s,setup.fuel);
    contains_one_charge::<_,N,D,_,_>(a,seed,roster,u,z,setup.service,s,setup.fuel);
}
}
