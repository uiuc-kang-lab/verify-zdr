use vstd::prelude::*;
use crate::{monitored_signing_callback as audit, offer_verifier_queries::Query,
    online_signing_adapter::{Normalizer,RawOracle}};

verus! {
// Exactly the oracle state, completed checks, chosen clock and monitor prefix
// at the return of client::approve_monitored. No issuer lookup is executed.
pub struct Cut<O:RawOracle> {
    pub oracle:O, pub now:u64, pub log:Seq<Query>, pub start:int, pub trace:Seq<audit::Observation>,
}
pub open spec fn at<K:Normalizer,O:RawOracle>(p:&audit::Port<K,O>,log:Seq<Query>,now:u64)->Cut<O> {
    Cut{oracle:p.oracle,now,log,start:audit::verifications(p.anchor@).len() as int,trace:p.trace()}
}
}
