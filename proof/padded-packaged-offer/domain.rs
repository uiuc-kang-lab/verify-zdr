//! The unchanged packaged-policy entry point uses the independently selected padded domain.
use crate::{attestation_acceptance::Primitives as Hash,nitro_client::Initiator,offer_policy_fields as cfg,
    offer_qualification as approval,packaged_offer as pkg,preimage};
use vstd::prelude::*;
verus! {
pub const DOMAIN:&[u8;66]=b"confined-tee/config/padded-v1\0one-request\0no-resume\0no-early-data\0";
pub open spec fn expected()->Seq<u8>{
    DOMAIN@+preimage::NOISE@+seq![0u8,0,64,8,0,0,240,0]
}
pub fn verify<P:Hash,N:Initiator>(authority:approval::AtTime<P>,noise:N,policy:&[u8],nonce:[u8;32],
    offer:&[u8],first:&mut[u8;48])->(out:Option<cfg::Qualified>)
    ensures out matches Some(q) ==> {
        &&& q.decoded.deployment[3]==P::sha256(expected()) && q.decoded.deployment[3]@==offer@.subrange(132,164)
        &&& pkg::selected::<P>(policy@,q.decoded)
        &&& q.receipt.challenge==nonce && q.receipt.verification_time==authority.instant
        &&& q.receipt.policy_sha256==P::sha256(policy@) && q.receipt.offer_sha256==P::sha256(offer@)
        &&& approval::witness::<P,N>(&authority,&q.receipt,offer@,q.decoded.pcrs,q.decoded.deployment)
    },
{
    proof {cfg::configuration_bytes();assert(preimage::CONFIGURATION@ =~= DOMAIN@);}
    pkg::verify_raw(authority,noise,policy,nonce,offer,first)
}
}
