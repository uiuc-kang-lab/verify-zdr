//! Bind the ordinary source cut once. Protect its input through internal emissions.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives,stream::Raw};
use roster::{duplex::Frame,stopped::History,noise,support,traffic,two};
use crate::{actors as a,application as app,confirmation as conf,dynamic as x,hybrid,ideal,interleaved as i,
    joint as g,machine as m,normalized,prices,raw_driver as r,raw_experiment as ex,raw_history as h,schedule,timed};
verus! {
pub struct Turn{pub input:g::Bytes,pub signal:g::Bytes,pub act:timed::Action<a::Command>}
pub struct State<B,C,G>{pub src:x::State<B,C>,pub history:h::Full,pub bank:r::Bank,pub lanes:Seq<r::Lane>,
    pub tape:Seq<r::Tick<(),C,G>>,pub held:Option<Turn>,pub problem:Option<r::Problem>}
#[verifier::reject_recursive_types(P)] #[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)] #[verifier::reject_recursive_types(G)]
pub struct Setup<P:Primitives,B,C,G>{
    pub src:x::Platform<P,B,C>,pub observer:r::Observer,
    pub geometry:spec_fn(r::Public,crate::wire_port::Read,usize,usize,G)->r::Geometry,pub rejected_vote:bool,
}
pub open spec fn choice<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>)->Option<(g::Bytes,g::Bytes,h::Choice)>{
    if s.problem.is_some() || s.tape.len()==0{None}else{match s.held{
        Some(q)=>Some((q.input,q.signal,h::Choice::Original(q.act))),None=>h::turn(r::lift(p.observer),s.history).0}}
}
pub open spec fn unit<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,source:x::State<B,C>,cmd:m::Command)->r::Setup<app::State,(),B,C,G>{
    let z=x::setup(p.src,source);let u=source.app;
    r::Setup{base:ex::Runtime{config:z.config,observer:r::lift(p.observer),ports:(z.ports)(i::views(u),i::phases(u)),
        core:conf::source_world::<D>(),memory:|v:app::State|ideal::project(v.2)},observer:p.observer,
        command:|_,_,_|cmd,ingest:|core:app::State,_:m::Event|core,geometry:p.geometry,rejected_vote:p.rejected_vote}
}
pub open spec fn raw<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,source:x::State<B,C>)->r::State<app::State,B,(),C,G>{
    r::State{core:i::core(x::setup(p.src,source),source.app),actor:source.app.actor,bank:s.bank,lanes:s.lanes,
        history:s.history,tape:s.tape,problem:s.problem}
}
pub open spec fn command<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>)->Option<m::Command>{
    match choice(p,s){None=>None,Some((b,t,h::Choice::Original(act)))=>Some(if admissible(p,s,Turn{input:b,signal:t,act}){x::command(x::task(p.src,s.src,b,t,act))}else{m::Command::Local}),
        Some(_)=>Some(m::Command::Local)}
}
pub open spec fn open<B,C>(u:i::State<B,C>,h:History,open:bool)->i::State<B,C>{i::opened(u,h,open)}
pub open spec fn saved<B,C,G>(s:State<B,C,G>,source:x::State<B,C>,q:Turn,e:m::Event)->State<B,C,G>{
    State{src:source,bank:r::published(s.bank,e),held:Some(q),..s}
}
pub open spec fn fault<B,C,G>(s:State<B,C,G>)->State<B,C,G>{State{problem:Some(r::Problem::Application),..s}}
pub open spec fn publish<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,src:x::State<B,C>,q:Turn,e:m::Event)->State<B,C,G>{
    let n=x::show::<D,_,_,_>(p.src,src,q.input,q.signal,q.act);let row=n.app.history.last();
    State{src:n,history:s.history.push(h::ordinary(q.signal,row.public,row.private)),bank:r::published(s.bank,e),held:None,tape:s.tape.skip(1),..s}
}
pub open spec fn take<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,e:m::Event)->State<B,C,G>{
    match choice(p,s){
        None=>s,
        Some((b,t,h::Choice::Original(act)))=>{let q=Turn{input:b,signal:t,act};let st=s.src;let z=x::setup(p.src,st);let u=st.app;
            if !admissible(p,s,q){fault(s)}else{
            match (x::task(p.src,st,b,t,act),e){
                (x::Task::Mark(j,r),m::Event::Local)=>saved(s,x::marked(st,j,r),q,e),
                (x::Task::OrdinaryStart(j),m::Event::Local) if j<p.src.coins.len() && j<z.idx.len() && j==u.seats.len()=>
                    {let issued=x::ordinary(p.src,st,j,t);let view=issued.app.seats[j as int].view;
                     let next=publish::<D,_,_,_,_>(p,s,issued,q,e);
                     State{bank:s.bank.insert((j,1),view.history.first).insert((j,2),view.history.second)
                        .insert((j,3),match view.traffic{Some(pair)=>pair.0,None=>None}),..next}},
                (x::Task::OrdinaryResponse(j,ok),m::Event::Local)=>{
                    let done=x::response(p.src,st,j,t,ok);let frame=done.app.seats[j as int].view.traffic.unwrap().1;
                    State{bank:s.bank.insert((j,4),frame),..saved(s,done,q,e)}},
                (x::Task::Application(i::Plan::Request(j,_,rec)),m::Event::Sent(k,m::Direction::Request,f)) if j==k=>
                    saved(s,x::State{app:i::sent_request(u,j,f,rec),..st},q,e),
                (x::Task::Application(i::Plan::Response(j,rec)),m::Event::Sent(k,m::Direction::Response,f)) if j==k=>
                    saved(s,x::State{app:i::sent_response(z,u,j,f,rec),..st},q,e),
                (x::Task::Application(i::Plan::Launch(j)),m::Event::Launched(k,h,ok)) if j==k && j==u.seats.len()=>
                    publish::<D,_,_,_,_>(p,s,x::State{app:open(u,h,ok),..st},q,e),
                (x::Task::Application(i::Plan::Show),m::Event::Local)=>publish::<D,_,_,_,_>(p,s,st,q,e),
                _=>fault(s)
            }}
        },
        Some((_,_,action))=>{
            let st=s.src;let cfg=unit::<D,_,_,_,_>(p,s,st,m::Command::Local);let w=raw(p,s,st);let n=r::accept(cfg,w,e);
            if n.problem.is_some(){State{problem:n.problem,..s}}else{
                let v=n.history.last();let log=match v.public{h::Event::Physical(_)=>st.log,h::Event::Application(event)=>
                    st.log.push(x::Entry::Round(g::Round{signal:v.signal,public:event,private:v.private}))};
                let u=i::State{app:n.core.2,actor:n.actor,history:h::project(n.history),tape:s.src.app.tape.skip(1),..st.app};
                State{src:x::State{app:u,log,..st},bank:n.bank,lanes:n.lanes,tape:n.tape,history:n.history,held:None,..s}
            }
        }
    }
}
pub open spec fn vote<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>)->bool{
    if s.problem.is_some(){p.rejected_vote}else{let l=s.src.app.actor.1;(p.observer.vote)(r::full(s.history),l.saved,l.inbox).0}
}
pub open spec fn driver<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>)->m::Driver<State<B,C,G>>{
    m::Driver{choose:|s|command(p,s),receive:|s,e|take::<D,_,_,_,_>(p,s,e),vote:|s|vote(p,s)}
}
pub proof fn stutter<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,source:x::State<B,C>,q:Turn,e:m::Event)
    requires s.tape.len()>0,s.problem.is_none(),
    ensures ({let n=saved(s,source,q,e);n.tape==s.tape && n.history==s.history && n.held==Some(q) &&
        choice(p,n)==Some((q.input,q.signal,h::Choice::Original(q.act)))}),
{}
pub proof fn launch<B,C>(u:i::State<B,C>,h:History,ok:bool)
    ensures open(u,h,ok)==i::opened(u,h,ok),open(u,h,ok).seats.last().view.history==h,
{}
pub proof fn original<S:Raw,D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,src:x::State<B,C>,q:Turn,e:m::Event,tick:ex::Tick<S,(),C>,physical:Seq<crate::demand::Lane<S>>)
    requires s.problem.is_none(),s.tape.len()>0,src.app.tape.len()>0,tick.coin.1==src.app.tape[0],tick.coin.1==s.tape[0].ordinary.1,
        physical.len()==s.lanes.len(),ex::separate(q.act,s.lanes.len()),
        h::turn(r::lift(p.observer),s.history).0==Some((q.input,q.signal,h::Choice::Original(q.act))),
    ensures ({
        let set=unit::<D,_,_,_,_>(p,s,src,command(p,s).unwrap_or(m::Command::Local));let w=raw(p,s,src);
        let before=ex::State{core:w.core,actor:w.actor,history:w.history,lanes:physical};
        let out=ex::step(r::native(set),before,tick);
        let n=publish::<D,_,_,_,_>(p,s,src,q,e);
        &&& out.is_some() && n.src.app.actor==out.unwrap().actor && n.src.app.app==out.unwrap().core.2 && n.history==out.unwrap().history
        &&& n.held.is_none() && n.tape==s.tape.skip(1) && n.bank==r::published(s.bank,e)
        &&& n.history.last().private==out.unwrap().history.last().private
        &&& r::accept(set,w,e).history==n.history && r::accept(set,w,e).actor==n.src.app.actor
        &&& r::accept(set,w,e).core.2==n.src.app.app
        &&& r::selector(set,w)==Some(command(p,s).unwrap_or(m::Command::Local))
    }),
{}
pub proof fn hidden<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,q:Turn,e:m::Event)
    requires choice(p,s)==Some((q.input,q.signal,h::Choice::Original(q.act))),admissible(p,s,q),
        ({let task=x::task(p.src,s.src,q.input,q.signal,q.act);
          match (task,e){
            (x::Task::Mark(_,_),m::Event::Local) | (x::Task::OrdinaryResponse(_,_),m::Event::Local)=>true,
            (x::Task::Application(i::Plan::Request(j,_,_)),m::Event::Sent(k,m::Direction::Request,_)) |
            (x::Task::Application(i::Plan::Response(j,_)),m::Event::Sent(k,m::Direction::Response,_))=>j==k,_=>false}}),
    ensures ({let n=take::<D,_,_,_,_>(p,s,e);n.problem.is_none() && n.history==s.history && n.tape==s.tape && n.held==Some(q)
        && choice(p,n)==Some((q.input,q.signal,h::Choice::Original(q.act))) &&
        n.src.app.history==s.src.app.history && n.src.app.tape==s.src.app.tape}),
{
    let task=x::task(p.src,s.src,q.input,q.signal,q.act);
    match (task,e){(x::Task::Mark(j,r),m::Event::Local)=>{},
        (x::Task::OrdinaryResponse(j,ok),m::Event::Local)=>{},
        (x::Task::Application(i::Plan::Request(j,_,r)),m::Event::Sent(k,m::Direction::Request,f))=>{},
        (x::Task::Application(i::Plan::Response(j,r)),m::Event::Sent(k,m::Direction::Response,f))=>{},_=>{}}
}
}
verus! {
pub open spec fn internal(t:x::Task)->bool{
    t is Mark || t is OrdinaryResponse || t matches x::Task::Application(i::Plan::Request(_,_,_) | i::Plan::Response(_,_))
}
pub open spec fn admissible<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,q:Turn)->bool{
    let u=s.src.app;let launched=q.act matches timed::Action::Ordinary(schedule::Action::NextLaunch);
    ex::separate(q.act,s.lanes.len()) && u.tape.len()>0 && (u.history.len()==0 || !(u.history.last().public is Halt)) &&
        (!launched || (u.seats.len()<p.src.base.idx.len() && timed::launched(u.history)<p.src.base.idx.len()))
}
pub proof fn reached<D:Hash,P:Primitives,B,C,G>(cs:Seq<m::Channel>,p:Setup<P,B,C,G>,st:m::State<State<B,C,G>>,q:Turn)
    requires choice(p,st.local)==Some((q.input,q.signal,h::Choice::Original(q.act))),admissible(p,st.local,q),
        x::aligned(cs,m::State{local:st.local.src,phases:st.phases}),cs.len()==p.src.base.idx.len(),cs.len()==p.src.coins.len(),
    ensures ({
        let s=st.local;let task=x::task(p.src,s.src,q.input,q.signal,q.act);let drv=driver::<D,_,_,_,_>(p);
        let n=m::step(cs,drv,st,x::command(task)).local;
        &&& (drv.choose)(s)==Some(x::command(task))
        &&& n.src==x::direct::<D,_,_,_>(cs,p.src,s.src,q.input,q.signal,q.act) && n.problem.is_none()
        &&& internal(task) ==> n.history==s.history && n.tape==s.tape && n.held==Some(q) &&
            choice(p,n)==Some((q.input,q.signal,h::Choice::Original(q.act)))
        &&& !internal(task) ==> n.history.len()==s.history.len()+1 && n.tape==s.tape.skip(1) && n.held.is_none() &&
            n.history.last().public==h::Event::Application(n.src.app.history.last().public) && n.history.last().private==n.src.app.history.last().private
    }),
{
    let s=st.local;let u=s.src;let task=x::task(p.src,u,q.input,q.signal,q.act);let drv=driver::<D,_,_,_,_>(p);
    match task{
        x::Task::Mark(j,r)=>{},
        x::Task::OrdinaryStart(j)=>{assert(j==u.app.seats.len() && j<p.src.coins.len() && x::corrupt(u,j));},
        x::Task::OrdinaryResponse(j,k)=>{},
        x::Task::Application(i::Plan::Launch(j))=>{
            assert(j==u.app.seats.len() && j<cs.len() && st.phases[j as int] is Waiting);
            let c=cs[j as int].state;launch(u.app,c.history,c.keys.is_some());},
        x::Task::Application(i::Plan::Request(j,op,r))=>{
            assert(j<u.app.seats.len() && x::honest(u,j) && st.phases[j as int] is Request);
            hidden::<D,_,_,_,_>(p,s,q,m::Event::Sent(j,m::Direction::Request,m::seal(cs[j as int],m::Direction::Request,op)));
        },
        x::Task::Application(i::Plan::Response(j,r))=>{assert(j<u.app.seats.len() && x::honest(u,j) && st.phases[j as int] is Response);},
        x::Task::Application(i::Plan::Show)=>{},
    }
}
pub proof fn any_cut<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,cs:Seq<m::Channel>,s:m::State<State<B,C,G>>,fuel:nat)
    ensures ({let end=m::run(cs,driver::<D,_,_,_,_>(p),s,fuel);let l=end.src.app.actor.1;
        (driver::<D,_,_,_,_>(p).vote)(end)==if end.problem.is_some(){p.rejected_vote}else{(p.observer.vote)(r::full(end.history),l.saved,l.inbox).0}}),
{}
pub proof fn comparison<N:noise::Primitives,D:Hash,P:Primitives,B,C,G>(roster:hybrid::Roster,p:Setup<P,B,C,G>,s:State<B,C,G>,fuel:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,hybrid::valid::<N,_>(roster,seq![],driver::<D,_,_,_,_>(p),s,fuel),
        normalized::priced::<N,_>(roster,seq![],driver::<D,_,_,_,_>(p),s,fuel,d,caps),
    ensures ({let drv=driver::<D,_,_,_,_>(p);d*traffic::dist(hybrid::score::<N,_>(roster,seq![],drv,s,fuel,true),
        hybrid::score::<N,_>(roster,seq![],drv,s,fuel,false))<=support::mass(hybrid::laws(roster))*prices::total(caps)}),
{normalized::comparison::<N,_>(roster,driver::<D,_,_,_,_>(p),s,fuel,d,caps);}
}
verus! {
pub open spec fn init<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,queue:crate::queue_game::State<()>,backend:B,keys:Seq<crate::wire_port::Read>,tape:Seq<r::Tick<(),C,G>>)->State<B,C,G>{
    State{src:x::initial(p.src,queue,backend,tape.map(|_,v:r::Tick<(),C,G>|v.ordinary.1)),
        history:seq![],bank:Map::empty(),lanes:keys.map(|_,ticket:crate::wire_port::Read|r::Lane{ticket,have:0,closed:false}),tape,held:None,problem:None}
}
pub open spec fn coherent<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>)->bool{
    s.held matches Some(q) ==> h::turn(r::lift(p.observer),s.history).0==Some((q.input,q.signal,h::Choice::Original(q.act)))
}
proof fn preserve<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,e:m::Event)
    requires coherent(p,s),ensures coherent(p,take::<D,_,_,_,_>(p,s,e)),
{
    if let Some((b,t,h::Choice::Original(act)))=choice(p,s){
        assert(h::turn(r::lift(p.observer),s.history).0==Some((b,t,h::Choice::Original(act))));
        match (x::task(p.src,s.src,b,t,act),e){
            (x::Task::Mark(_,_),_)=>{},(x::Task::OrdinaryResponse(_,_),_)=>{},(x::Task::OrdinaryStart(_),_)=>{},
            (x::Task::Application(i::Plan::Launch(_)),_)=>{},(x::Task::Application(i::Plan::Request(_,_,_)),_)=>{},
            (x::Task::Application(i::Plan::Response(_,_)),_)=>{},(x::Task::Application(i::Plan::Show),_)=>{},
        }
    }
}
pub proof fn stopped_choice<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,cs:Seq<m::Channel>,s:m::State<State<B,C,G>>,fuel:nat)
    requires coherent(p,s.local),
    ensures coherent(p,m::run(cs,driver::<D,_,_,_,_>(p),s,fuel)),decreases fuel,
{
    let drv=driver::<D,_,_,_,_>(p);if fuel>0{if let Some(cmd)=(drv.choose)(s.local){
        assert forall|e:m::Event|coherent(p,#[trigger] take::<D,_,_,_,_>(p,s.local,e)) by{preserve::<D,_,_,_,_>(p,s.local,e);}
        match cmd{m::Command::Launch(_)=>{},m::Command::Submit(_,_,_)=>{},m::Command::Local=>{}}
        stopped_choice::<D,_,_,_,_>(p,cs,m::step(cs,drv,s,cmd),(fuel-1) as nat);
    }}
}
}
verus! {
pub open spec fn clocks<B,C,G>(s:State<B,C,G>)->bool{
    s.src.app.tape==s.tape.map(|_,v:r::Tick<(),C,G>|v.ordinary.1) && s.src.app.history==h::project(s.history)
}
pub proof fn init_cut<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,q:crate::queue_game::State<()>,backend:B,keys:Seq<crate::wire_port::Read>,tape:Seq<r::Tick<(),C,G>>)
    ensures clocks(init(p,q,backend,keys,tape)) && coherent(p,init(p,q,backend,keys,tape)),
{}
proof fn published_clocks<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,src:x::State<B,C>,q:Turn,e:m::Event)
    requires clocks(s),s.tape.len()>0,src.app.history==s.src.app.history,src.app.tape==s.src.app.tape,
    ensures clocks(publish::<D,_,_,_,_>(p,s,src,q,e)),
{
    let n=publish::<D,_,_,_,_>(p,s,src,q,e);
    assert(n.tape.map(|_,v:r::Tick<(),C,G>|v.ordinary.1) =~= src.app.tape.skip(1));
    assert(n.history.drop_last() =~= s.history);
    assert(n.src.app.history =~= src.app.history.push(n.src.app.history.last()));
}
pub proof fn clock_step<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,e:m::Event)
    requires clocks(s),ensures clocks(take::<D,_,_,_,_>(p,s,e)),
{
    if let Some((b,t,action))=choice(p,s){match action{
        h::Choice::Original(act)=>{let q=Turn{input:b,signal:t,act};let st=s.src;let u=st.app;
          match (x::task(p.src,st,b,t,act),e){
            (x::Task::OrdinaryStart(j),m::Event::Local)=>published_clocks::<D,_,_,_,_>(p,s,x::ordinary(p.src,st,j,t),q,e),
            (x::Task::Application(i::Plan::Launch(j)),m::Event::Launched(k,h,ok))=>published_clocks::<D,_,_,_,_>(p,s,x::State{app:open(u,h,ok),..st},q,e),
            (x::Task::Application(i::Plan::Show),m::Event::Local)=>published_clocks::<D,_,_,_,_>(p,s,st,q,e),
            _=>{},
          }
        },
        _=>{let n=take::<D,_,_,_,_>(p,s,e);let cfg=unit::<D,_,_,_,_>(p,s,s.src,m::Command::Local);let w=raw(p,s,s.src);
            let v=r::accept(cfg,w,e);if v.problem.is_none(){
                assert(h::turn(r::lift(p.observer),s.history).0==Some((b,t,action)));
                match action{h::Choice::Receive(_)=>{},h::Choice::Finish(_)=>{},_=>{}}
                assert(v.tape==s.tape.skip(1));
                assert(v.tape.map(|_,x:r::Tick<(),C,G>|x.ordinary.1) =~= s.src.app.tape.skip(1));
            }}
    }}
}
pub proof fn bound_clocks<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,cs:Seq<m::Channel>,s:m::State<State<B,C,G>>,fuel:nat)
    requires clocks(s.local),ensures clocks(m::run(cs,driver::<D,_,_,_,_>(p),s,fuel)),decreases fuel,
{
    let drv=driver::<D,_,_,_,_>(p);if fuel>0{if let Some(cmd)=(drv.choose)(s.local){
        assert forall|e:m::Event|clocks(#[trigger] take::<D,_,_,_,_>(p,s.local,e)) by{clock_step::<D,_,_,_,_>(p,s.local,e);}
        match cmd{m::Command::Launch(_)=>{},m::Command::Submit(_,_,_)=>{},m::Command::Local=>{}}
        bound_clocks::<D,_,_,_,_>(p,cs,m::step(cs,drv,s,cmd),(fuel-1) as nat);
    }}
}
pub proof fn native_bank<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,q:Turn,j:nat)
    requires choice(p,s)==Some((q.input,q.signal,h::Choice::Original(q.act))),admissible(p,s,q),
        j==s.src.app.seats.len(),j<p.src.base.idx.len(),j<p.src.coins.len(),
        x::task(p.src,s.src,q.input,q.signal,q.act)==x::Task::OrdinaryStart(j),
    ensures ({let n=take::<D,_,_,_,_>(p,s,m::Event::Local);let issued=x::ordinary(p.src,s.src,j,q.signal);let v=issued.app.seats[j as int].view;
        n.bank[(j,1)]==v.history.first && n.bank[(j,2)]==v.history.second && n.bank[(j,3)]==match v.traffic{Some(pair)=>pair.0,None=>None}}),
{}
}
verus! {
// This source-side observer is used in the proof only, after the real raw observer chose q.
pub open spec fn fixed<P:Primitives,B,C>(p:x::Platform<P,B,C>,q:Turn)->x::Platform<P,B,C>{
    x::Platform{observe:|ns,s,i|{let orig=(p.observe)(ns,s,i);
        a::Observer{env:|_|Some((q.input,q.signal)),host:|_,_|q.act,..orig}},..p}
}
proof fn corrupt_open_aligned<D:Hash,P:Primitives,B,C>(cs:Seq<m::Channel>,p:x::Platform<P,B,C>,src:m::State<x::State<B,C>>,
    j:nat,b:g::Bytes,t:g::Bytes,act:timed::Action<a::Command>)
    requires x::aligned(cs,src),j==src.local.app.seats.len(),j<src.local.roles.len(),x::corrupt(src.local,j),
    ensures x::aligned(cs,m::State{local:x::show::<D,_,_,_>(p,x::ordinary(p,src.local,j,t),b,t,act),phases:src.phases}),
{
    let u=src.local;let addr=p.base.idx[j as int];let coin=p.coins[j as int];let o=(p.begin)(addr,coin,u.notes,g::host_history(u.app.history),t);
    let n=x::show::<D,_,_,_>(p,x::ordinary(p,u,j,t),b,t,act);
    match o.accepted{Some(c)=>{if x::fits(p,u,j,c) && x::history_matches(o.handshake,c.member.registration()){
        assert(n.app.seats.len()==j+1);}},None=>{}}
    assert(n.app.seats.len()==j+1 && n.roles==u.roles);
    assert forall|k:int|0<=k<cs.len() implies #[trigger] src.phases[k]==if k<n.app.seats.len() && x::honest(n,k as nat){n.app.seats[k].phase}else{m::Phase::Waiting} by{
        if k<j{assert(n.app.seats[k]==u.app.seats[k]);}if k==j{assert(!x::honest(n,k as nat));}
    }
}
pub proof fn aligned_step<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,cs:Seq<m::Channel>,st:m::State<State<B,C,G>>,cmd:m::Command)
    requires cs.len()==p.src.base.idx.len(),cs.len()==p.src.coins.len(),command(p,st.local)==Some(cmd),
        x::aligned(cs,m::State{local:st.local.src,phases:st.phases}),
    ensures ({let n=m::step(cs,driver::<D,_,_,_,_>(p),st,cmd);x::aligned(cs,m::State{local:n.local.src,phases:n.phases})}),
{
    let s=st.local;let u=s.src;let src=m::State{local:u,phases:st.phases};
    let drv=driver::<D,_,_,_,_>(p);let n=m::step(cs,drv,st,cmd);
    let (b,t,a)=choice(p,s).unwrap();
    match a{
        h::Choice::Original(act)=>{let q=Turn{input:b,signal:t,act};
            if admissible(p,s,q){
                reached::<D,_,_,_,_>(cs,p,st,q);
                let job=x::task(p.src,u,b,t,act);
                if let x::Task::OrdinaryStart(j)=job{
                    assert(j==u.app.seats.len() && j<u.roles.len() && x::corrupt(u,j));
                    corrupt_open_aligned::<D,_,_,_>(cs,p.src,src,j,b,t,act);
                    assert(n.phases==st.phases && n.local.src==x::show::<D,_,_,_>(p.src,x::ordinary(p.src,u,j,t),b,t,act));
                }else{
                    let fp=fixed(p.src,q);let cfg=x::setup(fp,u);assert(i::turn(cfg,u.app)==Some((b,t,act)));
                    x::step::<D,_,_,_>(cs,fp,src,b,t,act);
                    assert(x::task(fp,u,b,t,act)==job);
                    let next=m::step(cs,x::driver::<D,_,_,_>(fp),src,cmd);
                    match cmd{m::Command::Launch(_)=>{},m::Command::Submit(_,_,_)=>{},m::Command::Local=>{}}
                    assert(n.phases==next.phases);
                    match job{x::Task::OrdinaryResponse(j,ok)=>{assert(x::response(fp,u,j,t,ok)==x::response(p.src,u,j,t,ok));},
                        x::Task::Mark(_,_)=>{},x::Task::Application(i::Plan::Launch(_))=>{},x::Task::Application(i::Plan::Show)=>{},
                        x::Task::Application(i::Plan::Request(_,_,_))=>{},x::Task::Application(i::Plan::Response(_,_))=>{},_=>{}}
                    assert(next.local==n.local.src);
                }
            }else{assert(cmd==m::Command::Local && n.local.src==u);}
        },
        _=>{assert(cmd==m::Command::Local);
            assert(n.local.src.roles==u.roles && n.local.src.app.seats==u.app.seats && n.phases==st.phases);}
    }
}
pub proof fn aligned_cut<D:Hash,P:Primitives,B,C,G>(p:Setup<P,B,C,G>,cs:Seq<m::Channel>,s:m::State<State<B,C,G>>,fuel:nat)
    requires cs.len()==p.src.base.idx.len(),cs.len()==p.src.coins.len(),x::aligned(cs,m::State{local:s.local.src,phases:s.phases}),
    ensures ({let n=m::run(cs,driver::<D,_,_,_,_>(p),s,fuel);n.src.app.seats.len()<=n.src.roles.len()<=cs.len()}),
    decreases fuel,
{
    let drv=driver::<D,_,_,_,_>(p);if fuel>0{if let Some(cmd)=(drv.choose)(s.local){
        aligned_step::<D,_,_,_,_>(p,cs,s,cmd);aligned_cut::<D,_,_,_,_>(p,cs,m::step(cs,drv,s,cmd),(fuel-1) as nat);
    }}
}
}
verus! {
// Reached input state of the ordinary source world, after this arm's actual publication.
pub open spec fn installed<P:Primitives,B,C,G>(p:Setup<P,B,C,G>,s:State<B,C,G>,cs:Seq<m::Channel>,q:Turn)->x::State<B,C>{
    match x::task(p.src,s.src,q.input,q.signal,q.act){
        x::Task::OrdinaryStart(j)=>x::ordinary(p.src,s.src,j,q.signal),
        x::Task::Application(i::Plan::Launch(j))=>{let c=cs[j as int].state;
            x::State{app:open(s.src.app,c.history,c.keys.is_some()),..s.src}},
        _=>s.src,
    }
}
pub proof fn ordinary_cut<S:Raw,D:Hash,P:Primitives,B,C,G>(cs:Seq<m::Channel>,p:Setup<P,B,C,G>,st:m::State<State<B,C,G>>,q:Turn,
    tick:ex::Tick<S,(),C>,physical:Seq<crate::demand::Lane<S>>)
    requires coherent(p,st.local),clocks(st.local),choice(p,st.local)==Some((q.input,q.signal,h::Choice::Original(q.act))),admissible(p,st.local,q),
        cs.len()==p.src.base.idx.len(),cs.len()==p.src.coins.len(),x::aligned(cs,m::State{local:st.local.src,phases:st.phases}),
        physical.len()==st.local.lanes.len(),tick.coin.1==st.local.tape[0].ordinary.1,
        !internal(x::task(p.src,st.local.src,q.input,q.signal,q.act)),
    ensures ({let s=st.local;let cmd=command(p,s).unwrap();let n=m::step(cs,driver::<D,_,_,_,_>(p),st,cmd).local;
        let issued=installed(p,s,cs,q);let set=unit::<D,_,_,_,_>(p,s,issued,cmd);let w=raw(p,s,issued);
        let actual=ex::step(r::native(set),ex::State{core:w.core,actor:w.actor,history:s.history,lanes:physical},tick);
        &&& actual.is_some() && n.history==actual.unwrap().history && n.src.app.actor==actual.unwrap().actor
        &&& n.src.app.app==actual.unwrap().core.2 && n.held.is_none() && n.tape==s.tape.skip(1)
        &&& r::selector(set,w)==Some(cmd)
    }),
{
    let s=st.local;let issued=installed(p,s,cs,q);let task=x::task(p.src,s.src,q.input,q.signal,q.act);
    assert(h::turn(r::lift(p.observer),s.history).0==Some((q.input,q.signal,h::Choice::Original(q.act))));
    assert(s.src.app.tape[0]==s.tape[0].ordinary.1);
    reached::<D,_,_,_,_>(cs,p,st,q);
    let drv=driver::<D,_,_,_,_>(p);let n=m::step(cs,drv,st,x::command(task)).local;
    match task{
        x::Task::Application(i::Plan::Launch(j))=>{let c=cs[j as int].state;let e=m::Event::Launched(j,c.history,c.keys.is_some());
            assert(j<cs.len() && st.phases[j as int] is Waiting && j==s.src.app.seats.len());
            original::<S,D,_,_,_,_>(p,s,issued,q,e,tick,physical);
            assert(n==publish::<D,_,_,_,_>(p,s,issued,q,e));},
        x::Task::OrdinaryStart(j)=>{
            assert(j<s.src.roles.len() && j==s.src.app.seats.len());
            original::<S,D,_,_,_,_>(p,s,issued,q,m::Event::Local,tick,physical);},
        x::Task::Application(i::Plan::Show)=>original::<S,D,_,_,_,_>(p,s,issued,q,m::Event::Local,tick,physical),
        _=>{},
    }
}
}
