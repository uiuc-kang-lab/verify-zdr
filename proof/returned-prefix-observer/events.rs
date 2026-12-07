// The joint environment can see its private messages. The public client's
// returned wire view below carries only addressed, already accepted bytes.
use vstd::prelude::*;
use crate::{dispatch::Public,joint::{self as j,Address},journal::Wire,tape};
verus! {
pub enum Event {Returned(Wire),Settled(j::Round<Public>)}
pub open spec fn rounds(s:Seq<Event>)->j::History<Public> decreases s.len(){
    if s.len()==0{Seq::empty()}else{let h=rounds(s.drop_last());match s.last(){Event::Settled(r)=>h.push(r),_=>h}}
}
pub open spec fn transfers(s:Seq<Event>)->Seq<Wire> decreases s.len(){
    if s.len()==0{Seq::empty()}else{let w=transfers(s.drop_last());match s.last(){Event::Returned(r)=>w.push(r),_=>w}}
}
pub open spec fn observed(s:Seq<Event>,at:Address,code:u8)->bool decreases s.len(){
    s.len()>0 && (observed(s.drop_last(),at,code) || match s.last(){
        Event::Settled(r)=>tape::row_hit(r,at,code),_=>false})
}
pub proof fn extended(s:Seq<Event>,e:Event)
    ensures rounds(s.push(e))==match e{Event::Settled(r)=>rounds(s).push(r),_=>rounds(s)},
            transfers(s.push(e))==match e{Event::Returned(r)=>transfers(s).push(r),_=>transfers(s)},
{assert(s.push(e).drop_last() =~= s);}
pub proof fn status(s:Seq<Event>,at:Address,code:u8)
    ensures observed(s,at,code)==tape::vote(rounds(s),at,code),
    decreases s.len(),
{
    if s.len()>0{
        let p=s.drop_last();let e=s.last();assert(p.push(e) =~= s);
        status(p,at,code);extended(p,e);
        if let Event::Settled(r)=e{
            assert(rounds(s).drop_last() =~= rounds(p));assert(rounds(s).last()==r);
        }
    }
}
}
