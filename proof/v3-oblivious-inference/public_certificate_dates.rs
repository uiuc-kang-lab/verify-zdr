// Staged in attestation_path. A structural date check only needs the v3
// certificate fields and their validity sequence, before any signature work.
verus! {
pub open spec fn encoded_dates(b:Seq<u8>,lo:u64,hi:u64)->bool {
    exists|c:der::Certificate,f:der::Fields| #[trigger] der::fields(b,c,f)
        && validity(b,f.validity,lo,hi)
}
pub proof fn profile_dates(b:Seq<u8>,p:Profile)
    requires certificate_profile(b,p),
    ensures encoded_dates(b,p.not_before,p.not_after),
{
    reveal(certificate_profile);
    assert(der::fields(b,p.certificate,p.fields));
}

pub fn dates(bytes:&[u8])->(out:Option<(u64,u64)>)
    ensures forall|lo:u64,hi:u64| #[trigger] encoded_dates(bytes@,lo,hi) == (out==Some((lo,hi))),
{
    let c=match der::decode(bytes) {Some(c)=>c,None=>{
        assert forall|f:der::Fields,c:der::Certificate| !#[trigger] der::fields(bytes@,c,f) by {
            if der::fields(bytes@,c,f) {assert(der::certificate(bytes@,c));}
        }
        return None
    }};
    let f=match der::read_fields(bytes,&c) {Some(f)=>f,None=>return None};
    let out=validity_period(bytes,&f.validity);
    proof {
        if let Some((lo,hi))=out {assert(encoded_dates(bytes@,lo,hi));}
    }
    out
}

proof fn date_at_unique(b:Seq<u8>,t:der::Tlv,d:Date,s:der::Tlv,e:Date)
    requires date_encoding(b,t,d),date_encoding(b,s,e),s.start==t.start,
    ensures t==s,d==e,
{
    assert(s.content==t.content);
    assert(s.end==t.end);
}
proof fn digit_pair(b:Seq<u8>,at:int,k:int)
    requires digits(b,at,10),0<=k<=8,
    ensures digits(b,at+k,2),
{
    assert forall|i:int| 0<=i<2 implies 48<=#[trigger] b[(at+k)+i]<=57 by {
        assert(48<=b[at+(k+i)]<=57);
    }
}
}
