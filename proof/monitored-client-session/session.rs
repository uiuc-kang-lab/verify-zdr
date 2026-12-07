use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::{
    attested_client_session::{Channel, History, ID, Origin},
    client::{self, Primitives}, composition::Transport, effects::{self, Hash, Io}, handshake,
    monitored_signing_callback as audit, nitro_client::{Attested, Authority, Initiator},
    offer_qualification::AWS, offer_verifier_queries as q, online_signing_adapter as online,
    packaged_offer as packed, policy, stdout,
};
#[cfg(verus_keep_ghost)]
use crate::{
    attested_client_session::{authentic, delivered, signed, signed_session},
    client_approval_query_origin as origin, records,
};

verus! {
// The same session origin selects the wire, policy, timestamp and checked queries.
pub open spec fn session_approval<A:Authority,N:Initiator>(
    source:Origin<A>, nonce:&[u8;32], now:u64, queries:Seq<q::Query>,
)->bool {
    let selected=policy::Policy {
        platform:b"aws-nitro-enclaves-v1",measurement:&source.decoded.measurement,
        deployment:&source.decoded.deployment,
    };
    &&& now==source.approved.claims.verification_second@
    &&& origin::approved::<A,N>(&source.authority,selected,source.offer,nonce,source.approved,now,queries)
}
