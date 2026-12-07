//! Adaptive switching between enrolled packet channels at individual send operations.
use vstd::prelude::*;
use roster::{duplex::Frame,selected::Send,stopped::History,traffic_keys};
use crate::delayed::Parked;
verus! {
pub enum Direction {Request,Response}
pub enum Phase {Waiting,Request,Response,Ended}
pub enum Command {Launch(nat),Submit(nat,Direction,Option<Send>),Local}
pub enum Event {Launched(nat,History,bool),Sent(nat,Direction,Frame),Denied,Local}
pub struct Channel {pub state:Parked,pub bit:bool}
#[verifier::reject_recursive_types(S)]
pub struct Driver<S> {
    pub choose:spec_fn(S)->Option<Command>,pub receive:spec_fn(S,Event)->S,pub vote:spec_fn(S)->bool,
}
pub struct State<S> {pub local:S,pub phases:Seq<Phase>}
pub open spec fn initial<S>(s:S,size:nat)->State<S> {
    State{local:s,phases:Seq::new(size,|_:int|Phase::Waiting)}
}
pub open spec fn ready(p:Phase,d:Direction)->bool {
    match d {Direction::Request=>p is Request,Direction::Response=>p is Response}
}
pub open spec fn next(d:Direction)->Phase {
    match d {Direction::Request=>Phase::Response,Direction::Response=>Phase::Ended}
}
pub open spec fn publish<S>(z:Driver<S>,s:State<S>,i:nat,d:Direction,frame:Frame)->State<S> {
    State{local:(z.receive)(s.local,Event::Sent(i,d,frame)),phases:s.phases.update(i as int,next(d))}
}
pub open spec fn seal(c:Channel,d:Direction,op:Option<Send>)->Frame {
    let keys=c.state.keys.unwrap();
    traffic_keys::wire(op,c.bit,match d {Direction::Request=>keys.0,Direction::Response=>keys.1})
}
pub open spec fn step<S>(cs:Seq<Channel>,z:Driver<S>,s:State<S>,cmd:Command)->State<S> {
    match cmd {
        Command::Launch(i) if i<cs.len() && i<s.phases.len() && s.phases[i as int] is Waiting=>{
            let c=cs[i as int].state;let open=c.keys.is_some();
            State{local:(z.receive)(s.local,Event::Launched(i,c.history,open)),
                phases:s.phases.update(i as int,if open {Phase::Request}else{Phase::Ended})}
        },
        Command::Submit(i,d,op) if i<cs.len() && i<s.phases.len() && ready(s.phases[i as int],d)=>
            publish(z,s,i,d,seal(cs[i as int],d,op)),
        Command::Local=>State{local:(z.receive)(s.local,Event::Local),..s},
        _=>State{local:(z.receive)(s.local,Event::Denied),..s}
    }
}
pub open spec fn run<S>(cs:Seq<Channel>,z:Driver<S>,s:State<S>,fuel:nat)->S decreases fuel {
    if fuel==0 {s.local} else {match (z.choose)(s.local) {
        None=>s.local,Some(cmd)=>run(cs,z,step(cs,z,s,cmd),(fuel-1) as nat)
    }}
}
// Between focus sends the simulator retains only its public handshake and open flag.
// Recording an open epoch uses zero-length dummy keys. The scan stops before using either.
pub struct Outside {pub other:Seq<Channel>,pub focus:nat}
pub open spec fn insert(x:Outside,c:Channel)->Seq<Channel> {
    x.other.take(x.focus as int).push(c)+x.other.skip(x.focus as int)
}
pub open spec fn public(h:History,open:bool)->Channel {
    Channel{state:Parked{history:h,keys:if open{Some((seq![],seq![]))}else{None}},bit:false}
}
pub enum Cut<S> {End(S), Send(State<S>,Direction,Option<Send>,nat)}
pub open spec fn intercept<S>(x:Outside,z:Driver<S>,s:State<S>,cmd:Command)->bool {
    match cmd {
        Command::Submit(i,d,_)=>i==x.focus && i<=x.other.len() && i<s.phases.len() && ready(s.phases[i as int],d),
        _=>false
    }
}
pub open spec fn seek<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat)->Cut<S> decreases fuel {
    if fuel==0 {Cut::End(s.local)} else {match (z.choose)(s.local) {
        None=>Cut::End(s.local),
        Some(cmd)=>if intercept(x,z,s,cmd) {
            Cut::Send(s,cmd->Submit_1,cmd->Submit_2,(fuel-1) as nat)
        }else{
            seek(x,h,open,z,step(insert(x,public(h,open)),z,s,cmd),(fuel-1) as nat)
        }
    }}
}
pub open spec fn evaluate<S>(x:Outside,c:Channel,z:Driver<S>,cut:Cut<S>)->S {
    match cut {Cut::End(s)=>s,Cut::Send(s,d,op,n)=>run(insert(x,c),z,publish(z,s,x.focus,d,seal(c,d,op)),n)}
}
pub proof fn inserted(x:Outside,a:Channel,b:Channel)
    requires x.focus<=x.other.len(),
    ensures insert(x,a).len()==x.other.len()+1,insert(x,a)[x.focus as int]==a,
        forall|i:int|0<=i<insert(x,a).len() && i!=x.focus ==> #[trigger] insert(x,a)[i]==insert(x,b)[i],
{}
pub proof fn between<S>(x:Outside,c:Channel,z:Driver<S>,s:State<S>,cmd:Command)
    requires x.focus<=x.other.len(),!intercept(x,z,s,cmd),
    ensures step(insert(x,c),z,s,cmd)==step(insert(x,public(c.state.history,c.state.keys.is_some())),z,s,cmd),
{
    inserted(x,c,public(c.state.history,c.state.keys.is_some()));
    match cmd {Command::Launch(i)=>{},Command::Submit(i,_,_)=>{},Command::Local=>{}}
}
pub proof fn segment<S>(x:Outside,c:Channel,z:Driver<S>,s:State<S>,fuel:nat)
    requires x.focus<=x.other.len(),
    ensures run(insert(x,c),z,s,fuel)==evaluate(x,c,z,seek(x,c.state.history,c.state.keys.is_some(),z,s,fuel)),decreases fuel,
{
    if fuel>0 {
        if let Some(cmd)=(z.choose)(s.local) {
            if intercept(x,z,s,cmd) {inserted(x,c,c);}else{
                between(x,c,z,s,cmd);segment(x,c,z,step(insert(x,c),z,s,cmd),(fuel-1) as nat);
            }
        }
    }
}
pub open spec fn expects(phase:Phase,open:bool,d:Direction)->bool {
    match phase {Phase::Waiting=>open && d is Request,Phase::Request=>d is Request,
        Phase::Response=>d is Response,Phase::Ended=>false}
}
pub proof fn ordered<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat)
    requires x.focus<=x.other.len(),s.phases.len()==x.other.len()+1,
    ensures seek(x,h,open,z,s,fuel) matches Cut::Send(state,d,_,_) ==> state.phases.len()==s.phases.len()
        && ready(state.phases[x.focus as int],d) && expects(s.phases[x.focus as int],open,d),decreases fuel,
{
    if fuel>0 {
        if let Some(cmd)=(z.choose)(s.local) {
            if !intercept(x,z,s,cmd) {
                let cs=insert(x,public(h,open));let t=step(cs,z,s,cmd);inserted(x,public(h,open),public(h,open));
                match cmd {Command::Launch(_)=>{},Command::Submit(_,_,_)=>{},Command::Local=>{}}
                ordered(x,h,open,z,t,(fuel-1) as nat);
            }
        }
    }
}
}
