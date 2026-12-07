//! Authentication decisions at fresh, nonce-zero receives on a protected lane.
//! The checker supplies the CryptoVerif statements used by the interpretation.
use crate::*;
use vstd::prelude::*;

verus! {
pub struct Cut { pub rows:Seq<Row>, pub ctx:usize, pub first:Flight, pub second:Flight,
                 pub ciphertext:Seq<u8>, pub opened:bool }

pub open spec fn submitted(c:Cut)->bool {
    exists|id:usize| #[trigger] publication(c.rows,c.ctx,id,c.first,c.second,c.ciphertext)
}
pub open spec fn recognized(c:Cut)->bool {
    grant(c.rows,c.ctx,c.ciphertext) is One
}
pub open spec fn interpreted(c:Cut)->bool {
    &&& peer(c.rows,c.ctx)==Some((c.first,c.second))
    &&& submitted(c) ==> c.opened
}
pub open spec fn origin_failure(c:Cut)->bool {c.opened && !submitted(c)}
pub open spec fn repeated_first(c:Cut)->bool {duplicate(c.rows,c.ctx,c.first)}

// The decision uses the actual prefix ending just before this oracle call.
pub open spec fn reached(log:Log,i:int,opened:bool)->Option<Cut> {
    let (at,arg,out)=log[i];
    let rows=visible(log.take(i));
    match (at.channel,arg,out,peer(rows,at.context)) {
        (Input::ResponderReceive,Payload::Receive(v),Answer::Quiet,Some((first,second)))=>
            Some(Cut{rows,ctx:at.context,first,second,ciphertext:v@,opened}),
        _=>None,
    }
}

pub proof fn recorded(log:Log,i:int,opened:bool)
    requires 0<=i<log.len(),reached(log,i,opened) is Some,
    ensures ({
        let c=reached(log,i,opened)->Some_0;
        &&& (forall|id:usize| #[trigger] grants_at(log,i,c.ctx,id)==(grant(c.rows,c.ctx,c.ciphertext)==Owner::One(id)))
        &&& (query_driver::unique_lanes(charged(log)) ==> forall|j:int| 0<=j<i ==>
            (#[trigger] log[j]).0.channel!=Input::ResponderReceive || log[j].0.context!=c.ctx)
    }),
{
    let c=reached(log,i,opened)->Some_0;
    assert forall|j:int| 0<=j<i && query_driver::unique_lanes(charged(log)) implies
        (#[trigger] log[j]).0.channel!=Input::ResponderReceive || log[j].0.context!=c.ctx by {
        assert(charged(log)[j]==log[j].0);
        assert(charged(log)[i]==log[i].0);
    }
}

pub proof fn decision(c:Cut)
    requires interpreted(c),
    ensures recognized(c) ==> c.opened,
            recognized(c)!=c.opened ==> origin_failure(c) || repeated_first(c),
{
    if let Owner::One(id)=grant(c.rows,c.ctx,c.ciphertext) {
        lookup_origin(c.rows,c.ctx,id,c.first,c.second,c.ciphertext);
        assert(submitted(c));
    }
    if submitted(c) {
        let id=choose|id:usize| #[trigger] publication(c.rows,c.ctx,id,c.first,c.second,c.ciphertext);
        lookup_origin(c.rows,c.ctx,id,c.first,c.second,c.ciphertext);
    }
}

pub struct Trial { pub cuts:Seq<Cut>, pub tickets:nat }
pub open spec fn honest(t:Trial)->bool {
    forall|i:int| 0<=i<t.cuts.len() ==> #[trigger] interpreted(t.cuts[i])
}
pub enum Event { Mismatch, OriginFailure, RepeatedFirst }
pub open spec fn occurs(p:Event,c:Cut)->bool {
    match p {Event::Mismatch=>mismatch(c),Event::OriginFailure=>origin_failure(c),Event::RepeatedFirst=>repeated_first(c)}
}
pub open spec fn happens(t:Trial,p:Event)->bool {
    exists|i:int| 0<=i<t.cuts.len() && #[trigger] occurs(p,t.cuts[i])
}
pub open spec fn mismatch(c:Cut)->bool {recognized(c)!=c.opened}
pub open spec fn cost(law:Seq<Trial>,p:Event)->nat
    decreases law.len(),
{
    if law.len()==0 {0} else {cost(law.drop_last(),p)+if happens(law.last(),p){law.last().tickets}else{0}}
}

// Count a trial at most once per event, including when the observation stops
// while other issued sessions remain active.
pub proof fn discrepancy(law:Seq<Trial>)
    requires forall|i:int| 0<=i<law.len() ==> #[trigger] honest(law[i]),
    ensures cost(law,Event::Mismatch)<=cost(law,Event::OriginFailure)+cost(law,Event::RepeatedFirst),
    decreases law.len(),
{
    if law.len()>0 {
        let tail=law.drop_last(); let t=law.last();
        assert forall|i:int| 0<=i<tail.len() implies #[trigger] honest(tail[i]) by {assert(tail[i]==law[i]);}
        discrepancy(tail);
        assert(t==law[law.len()-1]);assert(honest(t));
        if happens(t,Event::Mismatch) {
            let i=choose|i:int| 0<=i<t.cuts.len() && #[trigger] occurs(Event::Mismatch,t.cuts[i]);
            decision(t.cuts[i]);
            if origin_failure(t.cuts[i]) {assert(occurs(Event::OriginFailure,t.cuts[i]));assert(happens(t,Event::OriginFailure));}
            else {assert(occurs(Event::RepeatedFirst,t.cuts[i]));assert(happens(t,Event::RepeatedFirst));}
        }
    }
}

// Each fixed arm has denominator W. In units of the fair-bit experiment
// (denominator 2W) the sum of their error masses pays each run-wide bound once.
pub proof fn both_arms(a:Seq<Trial>,b:Seq<Trial>,origin_tickets:nat,collision_tickets:nat)
    requires forall|i:int| 0<=i<a.len() ==> #[trigger] honest(a[i]),
             forall|i:int| 0<=i<b.len() ==> #[trigger] honest(b[i]),
             cost(a,Event::OriginFailure)+cost(b,Event::OriginFailure)<=origin_tickets,
             cost(a,Event::RepeatedFirst)+cost(b,Event::RepeatedFirst)<=collision_tickets,
    ensures cost(a,Event::Mismatch)+cost(b,Event::Mismatch)<=origin_tickets+collision_tickets,
{discrepancy(a);discrepancy(b);}
}
