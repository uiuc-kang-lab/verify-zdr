use vstd::prelude::*;
use crate::{client, monitored_signing_callback::Port, nitro_client::{Attested,Authority,Initiator},
    offer_verifier_queries::Query, online_signing_adapter::{self as online,RawOracle},
    policy::Policy, signing_key_identity::Keys};
#[cfg(verus_keep_ghost)]
use crate::{client_approval_query_origin as origin, monitored_session_owner as owner};

verus! {

/// The issuer snapshots are universally quantified proof data. They never
/// enter the verifier, the trusted clock, the handshake or the oracle.
pub fn approve<A:Authority,N:Initiator,O:RawOracle>(
    primitives:&mut Attested<A,N>,expected:Policy,nonce:&[u8;32],encoded:&[u8],
    first:&mut [u8;48],log:&mut Ghost<Seq<Query>>,time:&mut Ghost<u64>,port:&mut Port<Keys,O>)
    -> (out:Option<client::Accepted<N::Handshake>>)
    requires old(port).joined(old(log)@),old(log)@.len()==0,
        online::aligned::<A,Keys,O>(&old(primitives).authority),
    ensures final(port).joined(final(log)@),final(port).base==old(port).base,
        final(port).anchor==old(port).anchor,
        out matches Some(r) ==> r.valid() && client::accepted::<Attested<A,N>>(
            expected,encoded@,nonce,r,final(first)@)
            && origin::approved::<A,N>(&old(primitives).authority,expected,encoded@,nonce,r.approval(),final(time)@,final(log)@)
            && forall|at:Seq<owner::Row>| #[trigger] owner::faithful(&old(primitives).authority,final(port),at)
                && owner::root_seen(&old(primitives).authority,final(port),at,final(log)@)
                ==> owner::result::<A,N,O>(&old(primitives).authority,final(port),at,final(log)@,*nonce,r.approval()),
{
    let ghost authority=primitives.authority;
    let out=client::approve_monitored(primitives,expected,nonce,encoded,first,log,time,port);
    proof {
        if let Some(r)=&out {
            assert forall|at:Seq<owner::Row>| #[trigger] owner::faithful(&authority,port,at)
                && owner::root_seen(&authority,port,at,log@)
                implies owner::result::<A,N,O>(&authority,port,at,log@,*nonce,r.approval()) by {
                owner::issuer_owner::<A,N,O>(&authority,port,expected,encoded@,nonce,r.approval(),time@,log@,at);
            }
        }
    }
    out
}
}
