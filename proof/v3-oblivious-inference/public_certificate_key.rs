// Staged in attestation_path to share the production serial and algorithm checks.
verus! {
pub open spec fn encoded_key(bytes:Seq<u8>,key:Seq<u8>)->bool {
    exists|c:der::Certificate,f:der::Fields,a:der::Tlv,k:der::Tlv|
        #[trigger] der::fields(bytes,c,f) && positive(bytes,f.serial)
        && f.serial.end-f.serial.content<=21
        && (f.serial.end-f.serial.content<=20 || bytes[f.serial.content as int]==0)
        && bytes.subrange(f.algorithm.content as int,f.algorithm.end as int)==seq![6u8,8u8,42u8,134u8,72u8,206u8,61u8,4u8,3u8,3u8]
        && der::p384(bytes,f.spki) && #[trigger] der::tlv(bytes,f.spki.content as int,48,a)
        && #[trigger] der::tlv(bytes,a.end as int,3,k) && k.end==f.spki.end
        && k.content<k.end && bytes[k.content as int]==0
        && key==bytes.subrange(k.content as int+1,k.end as int) && crate::p384_signature::point_encoding(key)
}

pub proof fn profile_key(b:Seq<u8>,p:Profile)
    requires certificate_profile(b,p),
    ensures encoded_key(b,point_bytes(b,p)),
{
    reveal(certificate_profile);
    let a=choose|a:der::Tlv| der::tlv(b,p.fields.spki.content as int,48,a)
        && der::tlv(b,a.end as int,3,p.point);
    assert(der::fields(b,p.certificate,p.fields));
}

pub fn public_key(bytes:&[u8])->(out:Option<&[u8]>)
    ensures out matches Some(k) ==> encoded_key(bytes@,k@),
        forall|k:Seq<u8>| #[trigger] encoded_key(bytes@,k) ==> (out matches Some(s) && s@==k),
{
    let c=match der::decode(bytes) {Some(c)=>c,None=>{
        assert forall|c:der::Certificate,f:der::Fields| !#[trigger] der::fields(bytes@,c,f) by {
            if der::fields(bytes@,c,f) {assert(der::certificate(bytes@,c));}
        }
        return None
    }};
    let f=match der::read_fields(bytes,&c) {Some(f)=>f,None=>return None};
    if !serial_number(bytes,&f.serial) || !signature_algorithm(bytes,&f.algorithm)
        || !der::p384_key(bytes,&f.spki) {return None;}
    let a=match der::read(bytes,f.spki.content,48) {Some(t)=>t,None=>return None};
    let k=match der::read(bytes,a.end,3) {Some(t)=>t,None=>return None};
    if k.end!=f.spki.end || k.content==k.end || bytes[k.content]!=0 {return None;}
    let point=&bytes[k.content+1..k.end];
    if !crate::p384_signature::canonical_point(point) {return None;}
    assert(encoded_key(bytes@,point@));
    Some(point)
}
}
