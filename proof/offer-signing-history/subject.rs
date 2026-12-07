use vstd::prelude::*;
use crate::{attestation_der as der, attestation_path as path};
verus! {

// These projections are used only on a TLV admitted by the certificate parser.
pub open spec fn content(bytes:Seq<u8>, at:int)->int {
    at + if bytes[at+1]<128 { 2int } else if bytes[at+1]==129 { 3int } else { 4int }
}
pub open spec fn next(bytes:Seq<u8>, at:int)->int {
    content(bytes,at) + if bytes[at+1]<128 { bytes[at+1] as int }
        else if bytes[at+1]==129 { bytes[at+2] as int }
        else { bytes[at+2] as int*256 + bytes[at+3] as int }
}

pub open spec fn subject_key(tbs:Seq<u8>)->Seq<u8> {
    let version=content(tbs,0);
    let serial=next(tbs,version);
    let signing_algorithm=next(tbs,serial);
    let issuer=next(tbs,signing_algorithm);
    let validity=next(tbs,issuer);
    let subject=next(tbs,validity);
    let subject_public_key_info=next(tbs,subject);
    let key_algorithm=content(tbs,subject_public_key_info);
    let bits=next(tbs,key_algorithm);
    tbs.subrange(content(tbs,bits)+1,next(tbs,bits))
}

proof fn local_tlv(bytes:Seq<u8>, start:int, stop:int, t:der::Tlv, tag:u8)
    requires 0<=start<=t.start, t.end<=stop<=bytes.len(), der::tlv(bytes,t.start as int,tag,t),
    ensures content(bytes.subrange(start,stop),t.start as int-start)==t.content as int-start,
        next(bytes.subrange(start,stop),t.start as int-start)==t.end as int-start,
{
    let region=bytes.subrange(start,stop);
    let at=t.start as int;
    assert(region[at-start+1]==bytes[at+1]);
    if bytes[at+1]>=128 {
        assert(region[at-start+2]==bytes[at+2]);
        if bytes[at+1]!=129 { assert(region[at-start+3]==bytes[at+3]); }
    }
}

// An accepted child cannot replace its subject key by changing the outer DER.
pub proof fn signed_subject(bytes:Seq<u8>, p:path::Profile)
    requires path::certificate_profile(bytes,p),
    ensures subject_key(path::tbs_bytes(bytes,p))==path::point_bytes(bytes,p),
{
    reveal(path::certificate_profile);
    let t=p.certificate.tbs;
    let f=p.fields;
    let lo=t.start as int;
    let hi=t.end as int;
    let tbs=bytes.subrange(lo,hi);
    let a=choose|a:der::Tlv| der::tlv(bytes,f.spki.content as int,48,a)
        && der::tlv(bytes,a.end as int,3,p.point) && p.point.end==f.spki.end
        && p.point.content<p.point.end && bytes[p.point.content as int]==0;
    local_tlv(bytes,lo,hi,t,48);
    local_tlv(bytes,lo,hi,f.version,160);
    local_tlv(bytes,lo,hi,f.serial,2);
    local_tlv(bytes,lo,hi,f.algorithm,48);
    local_tlv(bytes,lo,hi,f.issuer,48);
    local_tlv(bytes,lo,hi,f.validity,48);
    local_tlv(bytes,lo,hi,f.subject,48);
    local_tlv(bytes,lo,hi,f.spki,48);
    local_tlv(bytes,lo,hi,a,48);
    local_tlv(bytes,lo,hi,p.point,3);
    assert(tbs.subrange(p.point.content as int+1-lo,p.point.end as int-lo)
        =~= bytes.subrange(p.point.content as int+1,p.point.end as int));
}
}
