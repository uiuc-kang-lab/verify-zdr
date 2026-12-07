use vstd::prelude::*;
use crate::{attestation_acceptance as att,attestation_document as doc,attestation_parser as cose,
    attestation_path as path,client,nitro_client::{self,Authority,Attested,Initiator},
    offer,policy,preimage};
use crate::client::Primitives as ClientPrimitives;
use crate::attestation_acceptance::Primitives as Hash;
verus! {
// EMBEDDED_NATIVE_DER
pub struct AtTime<P:Hash>{pub primitives:P,pub instant:u64}
impl<P:Hash> path::Primitives for AtTime<P>{
    open spec fn sha384(bytes:Seq<u8>)->[u8;48]{P::sha384(bytes)}
    open spec fn signature_valid(&self,key:Seq<u8>,digest:[u8;48],signature:Seq<u8>)->bool{
        self.primitives.signature_valid(key,digest,signature)
    }
    fn hash384(&self,b:&[u8])->Option<[u8;48]>{self.primitives.hash384(b)}
    fn verify_signature(&self,key:&[u8],digest:&[u8;48],sig:&[u8])->bool{
        self.primitives.verify_signature(key,digest,sig)
    }
}
impl<P:Hash> Hash for AtTime<P>{
    open spec fn sha256(bytes:Seq<u8>)->[u8;32]{P::sha256(bytes)}
    fn hash256(&self,b:&[u8])->[u8;32]{self.primitives.hash256(b)}
}
impl<P:Hash> Authority for AtTime<P>{
    open spec fn trust_root()->Seq<u8>{AWS@}
    open spec fn clock_result(&self,t:u64)->bool{t==self.instant}
    fn root(&self)->&[u8]{AWS}
    fn now(&self)->Option<u64>{Some(self.instant)}
}

pub struct Receipt{
    pub version:u32,pub challenge:[u8;32],pub verification_time:u64,pub offer_sha256:[u8;32],pub policy_sha256:[u8;32],
    pub responder_key:[u8;32],pub max_request_bytes:u32,pub max_response_bytes:u32,
}
pub open spec fn witness<P:Hash,N:Initiator>(a:&AtTime<P>,r:&Receipt,
        wire:Seq<u8>,pcrs:[[u8;48];3],deployment:[[u8;32];4])->bool{
    let evidence=wire.skip(176);let t=r.verification_time;
    exists|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(evidence,e) && att::parsed(e.payload@,v)
        && att::fresh(v.timestamp,t)
        && (0<v.timestamp && t as int*1000<=u64::MAX && v.timestamp as int<=t as int*1000+30000 && t as int*1000<=v.timestamp as int+300000)
        && v.cabundle@.len()>0 && v.cabundle@[0]@==AWS@
        && path::certified(a,AWS@,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),t,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && a.primitives.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && v.report_data==N::digest(preimage::binding_input(&r.challenge,&r.responder_key,
            &N::digest(preimage::deployment_input(&deployment))))
        && P::sha256(att::measurement_bytes(v.pcrs))==P::sha256(att::measurement_bytes(pcrs))
        && (v.pcrs==pcrs || att::measurement_bytes(v.pcrs)!=att::measurement_bytes(pcrs))
}
proof fn pcr_injective(a:[[u8;48];3],b:[[u8;48];3])
    ensures att::measurement_bytes(a)==att::measurement_bytes(b) ==> a==b,
{
    if att::measurement_bytes(a)==att::measurement_bytes(b){
        assert(att::domain().len()==25);
        assert forall|j:int| 0<=j<3 implies a@[j]==b@[j] by {
            assert(a@[j]@ =~= b@[j]@) by {
                assert forall|k:int| 0<=k<48 implies a@[j]@[k]==b@[j]@[k] by{
                    assert(att::measurement_bytes(a)[25+48*j+k]==a@[j]@[k]);
                    assert(att::measurement_bytes(b)[25+48*j+k]==b@[j]@[k]);
                }
            }
        }
        assert(a@ =~= b@);
    }
}

// Interface after ClientPolicy JSON decoding and validated hex fields. Digests
// and printed key/limit fields are represented as their underlying typed bytes.
pub fn verify_decoded<P:Hash,N:Initiator>(authority:AtTime<P>,noise:N,raw_policy:&[u8],challenge:[u8;32],
        raw_offer:&[u8],pcrs:&[[u8;48];3],deployment:&[[u8;32];4],local_first:&mut[u8;48])->(result:Option<Receipt>)
    ensures result matches Some(r) ==> {
        &&& r.version==1 && r.challenge==challenge && r.verification_time==authority.instant
        &&& r.offer_sha256==P::sha256(raw_offer@) && r.policy_sha256==P::sha256(raw_policy@)
        &&& r.responder_key@==raw_offer@.subrange(4,36)
        &&& r.max_request_bytes==16392 && r.max_response_bytes==61440
        &&& r.max_request_bytes==offer::word(raw_offer@,164) && r.max_response_bytes==offer::word(raw_offer@,168)
        &&& deployment@[0]@==raw_offer@.subrange(36,68) && deployment@[1]@==raw_offer@.subrange(68,100)
        &&& deployment@[2]@==raw_offer@.subrange(100,132) && deployment@[3]@==raw_offer@.subrange(132,164)
        &&& deployment@[3]==N::digest(preimage::configuration_input(r.max_request_bytes,r.max_response_bytes))
        &&& witness::<P,N>(&authority,&r,raw_offer@,*pcrs,*deployment)
        &&& forall|signed_policy:Seq<u8>| #[trigger] P::sha256(signed_policy)==r.policy_sha256 ==>
            raw_policy@==signed_policy || (raw_policy@!=signed_policy && P::sha256(raw_policy@)==P::sha256(signed_policy))
    },
{
    // NORMAL_INPUT_AND_DECODE_GUARDS
    let measurement=authority.hash256(&att::measurement_preimage(pcrs));
    let expected=policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&measurement,deployment};
    let verification_time=authority.instant;
    let offer_sha256=authority.hash256(raw_offer);let policy_sha256=authority.hash256(raw_policy);
    let mut verifier=Attested{authority,noise};
    // NORMAL_APPROVAL_AND_RECEIPT
    proof {
        let a=accepted.approval();let evidence=raw_offer@.skip(176);
        client::accepted_binding::<Attested<AtTime<P>,N>>(expected,raw_offer@,&challenge,accepted,final(local_first)@);
        let before=Attested{authority,noise};
        assert(before.at_call(evidence,a.claims));
        let (t,out)=choose|t:u64,out:att::Accepted| authority.clock_result(t)
            && #[trigger] att::authenticated(&authority,AWS@,evidence,t,&out) && nitro_client::maps(&out,a.claims);
        assert(t==verification_time);
        let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
            cose::original_fields(evidence,e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
            && path::certified(&authority,AWS@,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),t,key)
            && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
            && authority.primitives.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
            && out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data;
        assert(decoded.key==a.key);
        assert(a.deployment@ =~= deployment@);
        assert(preimage::deployment_input(&a.deployment) =~= preimage::deployment_input(deployment));
        assert(a.claims.measurement@==measurement@ && a.claims.binding==a.binding);
        assert(out.measurement()==measurement && out.report_data()==a.binding);
        let chain=v.cabundle@.map(|i:int,b:&[u8]| b@);
        assert(path::certified(&authority,AWS@,v.certificate@,chain,t,key));
        assert(chain.len()>0 && chain[0]==AWS@);
        pcr_injective(v.pcrs,*pcrs);
        assert(witness::<P,N>(&authority,&receipt,raw_offer@,*pcrs,*deployment));
    }
    Some(receipt)
}

}
