use vstd::prelude::*;
use crate::{attestation_document as doc,attestation_parser as cose,
    attestation_acceptance as att,attestation_path as path,nitro_client::Initiator,offer_qualification as q,preimage};
verus! {
pub open spec fn header(p:Seq<u8>,n:nat)->Seq<u8> {
    seq![0x84u8,0x6a,0x53,0x69,0x67,0x6e,0x61,0x74,0x75,0x72,0x65,0x31,0x44]+p+seq![0x40u8]+
    (if n<24 {seq![(64+n) as u8]} else if n<256 {seq![0x58u8,n as u8]}
     else {seq![0x59u8,(n/256) as u8,(n%256) as u8]})
}
// Each native iteration writes just the next source octet, increments initialized length,
// advances the source once, and preserves the already initialized prefix even if allocation moves.
pub open spec fn copied(initial:Seq<u8>,source:Seq<u8>,count:nat)->Seq<u8>
    decreases count,
{
    if count==0{initial}else{copied(initial,source,(count-1) as nat).push(source[count-1])}
}
pub proof fn progress(initial:Seq<u8>,source:Seq<u8>,count:nat)
    requires count<=source.len(),
    ensures copied(initial,source,count)==initial+source.take(count as int), decreases count,
{
    if count>0{progress(initial,source,(count-1) as nat);
        assert(source.take(count as int) =~= source.take(count as int-1).push(source[count-1]));
        assert((initial+source.take(count as int-1)).push(source[count-1]) =~= initial+source.take(count as int));}
    else {assert(initial+source.take(0) =~= initial);}
}
pub open spec fn message(protected:Seq<u8>,source:Seq<u8>)->Seq<u8> {
    copied(header(protected,source.len()),source,source.len())
}
pub proof fn canonical(protected:Seq<u8>,source:Seq<u8>)
    requires protected.len()==4,source.len()<=16384,
    ensures message(protected,source)==doc::signing_bytes(protected,source),
        message(protected,source).len()==source.len()+(if source.len()<24{19int}else if source.len()<256{20int}else{21int}),
{
    progress(header(protected,source.len()),source,source.len());
    assert(source.take(source.len() as int) =~= source);
    assert(header(protected,source.len()) =~=
        seq![132u8,106u8,83u8,105u8,103u8,110u8,97u8,116u8,117u8,114u8,101u8,49u8]
        +doc::byte_header(4)+protected+seq![64u8]+doc::byte_header(source.len() as int));
}
pub proof fn accepted_signature<P:att::Primitives,N:Initiator>(a:&q::AtTime<P>,receipt:&q::Receipt,
    offer:Seq<u8>,pcrs:[[u8;48];3],deployment:[[u8;32];4])
    requires q::witness::<P,N>(a,receipt,offer,pcrs,deployment),
    ensures exists|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(offer.skip(176),e) && att::parsed(e.payload@,v) &&
        path::certified(a,q::AWS@,v.certificate@,v.cabundle@.map(|_:int,b:&[u8]|b@),receipt.verification_time,key) &&
        e.signature@.len()==96 && message(e.protected@,e.payload@)==doc::signing_bytes(e.protected@,e.payload@) &&
        a.primitives.signature_valid(key,P::sha384(message(e.protected@,e.payload@)),e.signature@),
{
    let bytes=offer.skip(176);let t=receipt.verification_time;
    let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(bytes,e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
        && (0<v.timestamp && t as int*1000<=u64::MAX && v.timestamp as int<=t as int*1000+30000 && t as int*1000<=v.timestamp as int+300000)
        && v.cabundle@.len()>0 && v.cabundle@[0]@==q::AWS@
        && path::certified(a,q::AWS@,v.certificate@,v.cabundle@.map(|_:int,b:&[u8]|b@),t,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && a.primitives.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && v.report_data==N::digest(preimage::binding_input(&receipt.challenge,&receipt.responder_key,
            &N::digest(preimage::deployment_input(&deployment))))
        && P::sha256(att::measurement_bytes(v.pcrs))==P::sha256(att::measurement_bytes(pcrs))
        && (v.pcrs==pcrs || att::measurement_bytes(v.pcrs)!=att::measurement_bytes(pcrs));
    canonical(e.protected@,e.payload@);
    assert(e.signature@.len()==96 && a.primitives.signature_valid(key,P::sha384(message(e.protected@,e.payload@)),e.signature@));
}
}
