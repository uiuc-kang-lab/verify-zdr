//! Linearized byte instructions of the shared one-shot V3 release slot.
use crate::public_dispatcher as d;
use vstd::prelude::*;

verus! {
pub enum Event { Publish(u8), Probe, Other }
pub enum Result { Published(bool), Sample(Option<u8>), Other }

// Publish denotes arrival at the CAS, after the successful time check.
// A stop before that instruction has no slot effect.
pub open spec fn instruction(byte:u8,e:Event)->(u8,Result) {
    match e {
        Event::Publish(b)=>if b<=1 && byte==2 {(b,Result::Published(true))}
            else {(byte,Result::Published(false))},
        Event::Probe=>(3,Result::Sample(if byte<=1 {Some(byte)} else {None})),
        Event::Other=>(byte,Result::Other),
    }
}
pub open spec fn byte(h:Seq<Event>)->u8 decreases h.len() {
    if h.len()==0 {2} else {instruction(byte(h.drop_last()),h.last()).0}
}
pub open spec fn probed(h:Seq<Event>)->bool decreases h.len() {
    h.len()>0 && (h.last() is Probe || probed(h.drop_last()))
}
pub open spec fn first_value(h:Seq<Event>)->Option<u8> decreases h.len() {
    if h.len()==0 {None} else {
        match first_value(h.drop_last()) {
            Some(b)=>Some(b),
            None=>match h.last() {Event::Publish(b) if b<=1=>Some(b),_=>None},
        }
    }
}

pub proof fn exact(h:Seq<Event>)
    ensures byte(h)==(if probed(h) {3} else {first_value(h).unwrap_or(2)}),
        first_value(h) matches Some(b) ==> b<=1,
        instruction(byte(h),Event::Probe).1==Result::Sample(if probed(h) {None} else {first_value(h)}),
        probed(h) ==> forall|b:u8| #[trigger] instruction(byte(h),Event::Publish(b))==(3,Result::Published(false)),
    decreases h.len(),
{
    if h.len()>0 {exact(h.drop_last());}
}

// Instantiate the application dispatcher on an ordinary sole publisher with
// the authorized cutoff bit. h contains just the operations before the probe.
pub proof fn first_probe(h:Seq<Event>,p:d::Phase,cut:nat,gate:nat,sample:Option<nat>,op:Option<d::Opportunity>)
    requires !probed(h),p.reached,
        first_value(h).is_some() ==> (sample matches Some(t) && cut<=t<gate),
        first_value(h) matches Some(b) ==> b==(if d::bit(p,cut) {1u8} else {0u8}),
    ensures ({
        let phase=d::Phase{latch_stamp:if first_value(h).is_some() {sample} else {None},readable:true,..p};
        let result=instruction(byte(h),Event::Probe).1;
        &&& d::available(phase,cut,gate)==(result matches Result::Sample(Some(_)))
        &&& result matches Result::Sample(Some(b)) ==> (b==1)==d::bit(p,cut)
        &&& d::leak(phase,cut)==d::leak(p,cut)
        &&& d::issued(phase,cut,gate,op)==match (result,op) {
            (Result::Sample(Some(_)),Some(o)) if o.wake>=gate=>o.send,
            _=>None,
        }
    }),
{exact(h);}
}
