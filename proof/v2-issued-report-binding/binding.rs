use vstd::prelude::*;
use crate::{attestation_parser as cose,attestation_document as doc,attestation_acceptance as att,
    attested_client_session as client,nitro_client::{Authority,Initiator}};
verus! {
// One successful issuer call returned this byte string for the supplied user_data.
pub open spec fn returns_binding(bytes:Seq<u8>,user_data:[u8;32])->bool {
    exists|e:cose::Envelope,c:doc::ParsedClaims| #[trigger] cose::original_fields(bytes,e)
        && #[trigger] att::parsed(e.payload@,c) && c.report_data==user_data
}
// ORIGINAL ENVELOPE UNIQUENESS

pub proof fn approved_field<A:Authority,N:Initiator>(o:client::Origin<A>,raw:Seq<u8>,nonce:&[u8;32],binding:[u8;32])
    requires client::authentic::<A,N>(o,raw,nonce),returns_binding(o.offer.skip(176),binding),
    ensures o.approved.binding==binding,
{
    reveal(client::authentic);
    reveal(client::signed);
    let b=o.offer.skip(176);
    let (issued,ic)=choose|e:cose::Envelope,c:doc::ParsedClaims| cose::original_fields(b,e)
        && att::parsed(e.payload@,c) && c.report_data==binding;
    let (accepted,ac)=choose|e:cose::Envelope,c:doc::ParsedClaims| cose::original_fields(b,e)
        && att::parsed(e.payload@,c) && c.report_data==o.approved.binding;
    envelope(b,issued,accepted);
    crate::signed_fields::determinate(accepted.payload@,ic,ac);
}
}
