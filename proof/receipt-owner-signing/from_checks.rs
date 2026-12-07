use vstd::prelude::*;
use crate::{attestation_acceptance as att, offer_signing_history::{self as origin, Check},
    signed_certificate_subject as subject};
use super::{accounted, embedded, enrolled, enrollment_gap, follow, run, table_correspondence, Event};
verus! {

// Reuse the checked chain induction with the actual source dispatches.
pub proof fn from_checks<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,
    events:Seq<Event<K>>,pos:Seq<int>,calls:Seq<Check>)
    requires calls.len()>0, embedded(events,pos,calls), enrolled(events,pos[0],id(calls[0].key)),
        forall|i:int| 0<=i<calls.len() ==> #[trigger] origin::checked(p,calls[i]),
        forall|i:int| 0<=i<calls.len()-1 ==> #[trigger] subject::subject_key(calls[i].message)==calls[i+1].key,
    ensures accounted(id,events,pos,calls,calls.len() as int) || run(p,id,events).missing
        || exists|i:int| #[trigger] enrollment_gap(id,events,pos,calls,i),
{
    follow(p,id,events,pos,calls,0);
    table_correspondence(p,id,events);
}
}
