use vstd::prelude::*;
use crate::packet_events::*;
verus! {

pub open spec fn event(site:Site,f:Fields)->Event { Event{site,fields:f,receipt:None} }

pub proof fn later_sender(f:Fields,fd:spec_fn(Seq<u8>)->Seq<u8>)
    ensures ({let es=seq![event(Site::ReceiveI,f),event(Site::SendR,f)];
        counts(Query::InitiatorReceives,es,fd) && !prefix_counts(Query::InitiatorReceives,es,fd)
        && same_at(Query::InitiatorReceives,es,0,1,fd) && !match_at(Query::InitiatorReceives,es,0,1,fd)}),
{
    let q=Query::InitiatorReceives; let es=seq![event(Site::ReceiveI,f),event(Site::SendR,f)];
    let first=es.take(1);
    reveal_with_fuel(number,4);
    assert(es.drop_last() =~= first);
    assert forall|i:int| 0<=i<es.len() && antecedent(q,#[trigger] es[i]) implies
        receipt_ok(q,es[i],fd) && number(q,es,es[i].fields,true)<=number(q,es,es[i].fields,false) by {
        assert(i==0 || i==1);
    }
    assert(!counts(q,first,fd)) by { assert(antecedent(q,first[0])); }
    assert(!prefix_counts(q,es,fd)) by { if prefix_counts(q,es,fd) {assert(counts(q,es.take(1),fd));} }
}

pub proof fn each_query(f:Fields,fd:spec_fn(Seq<u8>)->Seq<u8>)
    ensures ({let es=seq![event(Site::SendR,f),event(Site::ReceiveI,f),Event{site:Site::Receipt,fields:f,receipt:Some(fd(f.ciphertext))}];
        match_at(Query::InitiatorReceives,es,1,0,fd) && match_at(Query::Receipt,es,2,0,fd)
        && counts(Query::InitiatorReceives,es,fd) && counts(Query::Receipt,es,fd)}),
{
    let es=seq![event(Site::SendR,f),event(Site::ReceiveI,f),Event{site:Site::Receipt,fields:f,receipt:Some(fd(f.ciphertext))}];
    reveal_with_fuel(number,5);
    assert forall|q:Query,i:int| 0<=i<es.len() && #[trigger] antecedent(q,es[i]) implies
        receipt_ok(q,es[i],fd) && number(q,es,es[i].fields,true)<=number(q,es,es[i].fields,false) by {
        assert(i==0 || i==1 || i==2);
    }
}

pub proof fn one_send_two_receives(f:Fields,fd:spec_fn(Seq<u8>)->Seq<u8>)
    ensures ({let es=seq![event(Site::SendI,f),event(Site::ReceiveR,f),event(Site::ReceiveR,f)];
        match_at(Query::ResponderReceives,es,1,0,fd) && match_at(Query::ResponderReceives,es,2,0,fd)
        && !counts(Query::ResponderReceives,es,fd)}),
{
    let es=seq![event(Site::SendI,f),event(Site::ReceiveR,f),event(Site::ReceiveR,f)];
    reveal_with_fuel(number,5); assert(antecedent(Query::ResponderReceives,es[1]));
}
}
