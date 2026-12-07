use vstd::prelude::*;
use crate::{
    active_record_exchange::{Record, Records},
    causal_record_authentication::{self as game, Action, Event, Label},
};

verus! {

/// Only external calls carry user-supplied fields. Watched slots carry no
/// bytes, key or answer; those are read from the endpoint capabilities.
pub enum Slot {
    ClientSeal,
    ClientOpen,
    ServiceOpen,
    ServiceSeal,
    Other(Event),
}

pub struct Source {
    pub session: nat,
    pub client: Records,
    pub service: Option<Records>,
}

pub struct Order {
    pub client_seal: int,
    pub client_open: int,
    pub service: Option<(int,int)>, // accepted request, sealed response
}

pub open spec fn scheduled(plan: Seq<Slot>, o: Order, reached: bool) -> bool {
    &&& 0 <= o.client_seal < o.client_open < plan.len()
    &&& o.service.is_some() == reached
    &&& match o.service {
        Some((receive,send)) => 0 <= receive < send < plan.len(),
        None => true,
    }
    &&& forall|i:int| 0 <= i < plan.len() ==> {
        let slot = #[trigger] plan[i];
        &&& (slot is ClientSeal) == (i == o.client_seal)
        &&& (slot is ClientOpen) == (i == o.client_open)
        &&& (slot is ServiceOpen) == (o.service.is_some() && i == o.service.unwrap().0)
        &&& (slot is ServiceSeal) == (o.service.is_some() && i == o.service.unwrap().1)
    }
}

pub open spec fn opening(session:nat, to_service:bool, r:Record) -> Event {
    Event {
        label: Label{session,to_service},
        ctx: game::first(r.key),
        action: Action::Open{cipher:r.ciphertext,answer:Some(r.plaintext)},
    }
}

pub open spec fn sealing(session:nat, to_service:bool, r:Record) -> Event {
    Event {
        label: Label{session,to_service},
        ctx: game::first(r.key),
        action: Action::Seal{plain:r.plaintext,cipher:r.ciphertext},
    }
}

pub open spec fn event(s:Source, slot:Slot) -> Event {
    match slot {
        Slot::ClientSeal => sealing(s.session,true,s.client.outbound),
        Slot::ClientOpen => opening(s.session,false,s.client.inbound),
        Slot::ServiceOpen => opening(s.session,true,s.service.unwrap().inbound),
        Slot::ServiceSeal => sealing(s.session,false,s.service.unwrap().outbound),
        Slot::Other(e) => e,
    }
}

pub open spec fn ledger(s:Source, plan:Seq<Slot>) -> Seq<Event> {
    Seq::new(plan.len(), |i:int| event(s,plan[i]))
}

pub proof fn prefix(s:Source, plan:Seq<Slot>, cut:int)
    requires 0<=cut<=plan.len(),
    ensures ledger(s,plan).take(cut) == ledger(s,plan.take(cut)),
{
    assert(ledger(s,plan).take(cut) =~= ledger(s,plan.take(cut)));
}

/// Projections preserve occurrence order, even when all operation arguments
/// compare equal. A source slot never replaces an external call.
pub proof fn positions(s:Source, plan:Seq<Slot>, o:Order)
    requires scheduled(plan,o,s.service.is_some()),
    ensures
        ledger(s,plan)[o.client_seal] == sealing(s.session,true,s.client.outbound),
        ledger(s,plan)[o.client_open] == opening(s.session,false,s.client.inbound),
        o.service.is_some() ==> ({
            let (r,w)=o.service.unwrap();
            &&& ledger(s,plan)[r] == opening(s.session,true,s.service.unwrap().inbound)
            &&& ledger(s,plan)[w] == sealing(s.session,false,s.service.unwrap().outbound)
        }),
        forall|i:int| 0<=i<plan.len() && (#[trigger] plan[i]) is Other ==>
            ledger(s,plan)[i] == plan[i]->Other_0,
{
    assert(plan[o.client_seal] is ClientSeal);
    assert(plan[o.client_open] is ClientOpen);
    if let Some((r,w)) = o.service {
        assert(plan[r] is ServiceOpen);
        assert(plan[w] is ServiceSeal);
    }
}

/// A counterexample to claiming that the peer must have sealed *earlier*:
/// both local program orders permit the client to accept before any service
/// witness, or before the service's response seal.
pub proof fn local_orders()
    ensures
        scheduled(seq![Slot::ClientSeal,Slot::ClientOpen],Order{client_seal:0,client_open:1,service:None},false),
        scheduled(seq![Slot::ClientSeal,Slot::ServiceOpen,Slot::ClientOpen,Slot::ServiceSeal],
                  Order{client_seal:0,client_open:2,service:Some((1,3))},true),
{
    let early=seq![Slot::ClientSeal,Slot::ClientOpen];
    assert forall|i:int| 0<=i<early.len() implies
        ((#[trigger] early[i]) is ClientSeal)==(i==0)
        && (early[i] is ClientOpen)==(i==1) && !(early[i] is ServiceOpen) && !(early[i] is ServiceSeal)
        by { assert(i==0 || i==1); }
    let late=seq![Slot::ClientSeal,Slot::ServiceOpen,Slot::ClientOpen,Slot::ServiceSeal];
    assert forall|i:int| 0<=i<late.len() implies
        ((#[trigger] late[i]) is ClientSeal)==(i==0) && (late[i] is ClientOpen)==(i==2)
        && (late[i] is ServiceOpen)==(i==1) && (late[i] is ServiceSeal)==(i==3)
        by { assert(i==0 || i==1 || i==2 || i==3); }
}
}
