//! Infer exactly the feasible kernel byte counts from the history available at a cut.
use vstd::prelude::*;
verus! {
pub enum Event {Begin(nat), SenderReturn(nat), PeerReturn(nat), Wait}
pub struct State {pub returned:nat,pub received:nat,pub outstanding:Option<nat>}
pub open spec fn initial()->State {State{returned:0,received:0,outstanding:None}}
pub open spec fn high(s:State)->nat {s.returned+s.outstanding.unwrap_or(0)}
pub open spec fn low(s:State)->nat {if s.received>s.returned {s.received}else{s.returned}}
pub open spec fn valid(s:State)->bool {s.received<=high(s)}
pub open spec fn step(s:State,e:Event)->Option<State> {
    match e {
        Event::Begin(n) if s.outstanding.is_none()=>Some(State{outstanding:Some(n),..s}),
        Event::SenderReturn(n) if s.outstanding.is_some() && n<=s.outstanding.unwrap()
            && s.received<=s.returned+n=>Some(State{returned:s.returned+n,outstanding:None,..s}),
        Event::PeerReturn(n) if s.received+n<=high(s)=>Some(State{received:s.received+n,..s}),
        Event::Wait=>Some(s),_=>None
    }
}
pub open spec fn scan(log:Seq<Event>)->Option<State> decreases log.len() {
    if log.len()==0 {Some(initial())} else {match scan(log.drop_last()) {None=>None,Some(s)=>step(s,log.last())}}
}

// Independent semantics. The transport can accept more bytes of an outstanding send
// between observed cuts. A peer return consumes only accepted bytes. A sender
// return accounts for the entire acceptance of this one send, including prior cuts.
pub struct Kernel {pub returned:nat,pub received:nat,pub pending:Option<nat>,pub accepted:nat}
pub open spec fn legal(before:Kernel,e:Event,after:Kernel)->bool {
    &&& after.accepted>=before.accepted
    &&& match e {
        Event::Begin(n)=> before.pending.is_none() && after.pending==Some(n) &&
            after.returned==before.returned && after.received==before.received && after.accepted<=before.returned+n,
        Event::SenderReturn(n)=> before.pending matches Some(cap) && n<=cap && after.pending.is_none() &&
            after.returned==before.returned+n && after.received==before.received && after.accepted==after.returned,
        Event::PeerReturn(n)=> after.pending==before.pending && after.returned==before.returned &&
            after.received==before.received+n && after.received<=after.accepted &&
            after.accepted<=before.returned+before.pending.unwrap_or(0),
        Event::Wait=>after.pending==before.pending && after.returned==before.returned &&
            after.received==before.received && after.accepted<=before.returned+before.pending.unwrap_or(0)
    }
}
pub open spec fn at(s:State,k:nat)->Kernel {Kernel{returned:s.returned,received:s.received,pending:s.outstanding,accepted:k}}
pub open spec fn reachable(log:Seq<Event>,end:Kernel)->bool decreases log.len() {
    if log.len()==0 {end==at(initial(),0)} else {
        exists|before:Kernel| reachable(log.drop_last(),before) && #[trigger] legal(before,log.last(),end)
    }
}
pub open spec fn describes(out:Option<State>,node:Kernel)->bool {
    match out {Some(s)=>valid(s) && low(s)<=node.accepted<=high(s) && node==at(s,node.accepted),None=>false}
}
pub proof fn sound(log:Seq<Event>,end:Kernel)
    requires reachable(log,end), ensures describes(scan(log),end), decreases log.len(),
{
    if log.len()>0 {
        let before=choose|b:Kernel| reachable(log.drop_last(),b) && #[trigger] legal(b,log.last(),end);
        sound(log.drop_last(),before);
        match log.last() {Event::Begin(_)=>{},Event::SenderReturn(_)=>{},Event::PeerReturn(_)=>{},Event::Wait=>{}}
    }
}
pub proof fn complete(log:Seq<Event>,s:State,k:nat)
    requires scan(log)==Some(s),low(s)<=k<=high(s),
    ensures reachable(log,at(s,k)),decreases log.len(),
{
    if log.len()>0 {
        let prefix=log.drop_last();let prev=scan(prefix).unwrap();let e=log.last();
        assert(scan(prefix).is_some() && step(prev,e)==Some(s));
        match e {Event::Begin(_)=>{},Event::SenderReturn(_)=>{},Event::PeerReturn(_)=>{},Event::Wait=>{}}
        // Every observed prefix of an accepted log itself has a feasible minimum.
        prefix_valid(prefix,prev);
        complete(prefix,prev,low(prev));
        assert(legal(at(prev,low(prev)),e,at(s,k)));
    }
}
pub proof fn prefix_valid(log:Seq<Event>,s:State)
    requires scan(log)==Some(s),ensures valid(s),low(s)<=high(s),decreases log.len(),
{
    if log.len()>0 {
        let p=scan(log.drop_last()).unwrap();assert(scan(log.drop_last()).is_some());prefix_valid(log.drop_last(),p);
        match log.last() {Event::Begin(_)=>{},Event::SenderReturn(_)=>{},Event::PeerReturn(_)=>{},Event::Wait=>{}}
    }
}
pub proof fn exact(log:Seq<Event>,end:Kernel)
    ensures reachable(log,end)==describes(scan(log),end),
{
    if reachable(log,end) {sound(log,end);}
    if describes(scan(log),end) {complete(log,scan(log).unwrap(),end.accepted);}
}
// Choosing the lower endpoint at every cut gives one causal witness for the whole log.
pub proof fn minimum_step(s:State,e:Event,t:State)
    requires valid(s),step(s,e)==Some(t),
    ensures legal(at(s,low(s)),e,at(t,low(t))),
{match e {Event::Begin(_)=>{},Event::PeerReturn(_)=>{},Event::SenderReturn(_)=>{},Event::Wait=>{}}}

pub proof fn read_ahead_example()
    ensures ({
        let read=seq![Event::Begin(7),Event::PeerReturn(3),Event::Wait];
        &&& scan(read)==Some(State{returned:0,received:3,outstanding:Some(7)})
        &&& scan(read.push(Event::SenderReturn(2))).is_none()
        &&& scan(read.push(Event::SenderReturn(5)))==Some(State{returned:5,received:3,outstanding:None})
    }),
{reveal_with_fuel(scan,5);}

}
