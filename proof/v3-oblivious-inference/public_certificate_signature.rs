// Staged in attestation_path so the reader uses the production DER-to-r||s conversion.
verus! {
pub open spec fn signed_certificate(b:Seq<u8>,tbs:Seq<u8>,signature:Seq<u8>)->bool {
    exists|c:der::Certificate| #[trigger] der::certificate(b,c) && signature_bytes(b,c,signature)
        && tbs==b.subrange(c.tbs.start as int,c.tbs.end as int)
}
pub fn certificate_operands(bytes:&[u8])->(result:Option<(&[u8],[u8;96])>)
    ensures result matches Some((t,s)) ==> signed_certificate(bytes@,t@,s@),
        forall|t:Seq<u8>,s:Seq<u8>| #[trigger] signed_certificate(bytes@,t,s) ==>
            (result matches Some((r,b)) && r@==t && b@==s),
{
    let c=match der::decode(bytes) {Some(c)=>c,None=>return None};
    let signature=match certificate_signature(bytes,&c) {Some(s)=>s,None=>return None};
    let tbs=&bytes[c.tbs.start..c.tbs.end];
    assert(signed_certificate(bytes@,tbs@,signature@));
    Some((tbs,signature))
}
pub proof fn profile_signature(b:Seq<u8>,p:Profile)
    requires certificate_profile(b,p),
    ensures signed_certificate(b,tbs_bytes(b,p),p.signature@),
{
    reveal(certificate_profile);
    assert(der::certificate(b,p.certificate));
}
}
