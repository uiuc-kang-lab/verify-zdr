use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_document as doc, nitro_client::Initiator,
    offer, offer_qualification::{self as approval, AtTime, Receipt}, preimage};
use crate::attestation_acceptance::Primitives as Hash;

verus! {
pub struct Fields<'a> {
    pub version:u32, pub model_bytes:usize,
    pub executable:&'a [u8], pub model:&'a [u8], pub tokenizer:&'a [u8],
    pub pcr0:&'a [u8], pub pcr1:&'a [u8], pub pcr2:&'a [u8],
}
pub struct Decoded {
    pub pcrs:[[u8;48];3], pub deployment:[[u8;32];4], pub measurement:[u8;32],
    pub deployment_digest:[u8;32],
}
pub struct Qualified { pub decoded:Decoded, pub receipt:Receipt }

pub open spec fn nibble(c:u8)->int {
    if 48<=c<=57 { c as int-48 }
    else if 65<=c<=70 { c as int-65+10 }
    else if 97<=c<=102 { c as int-97+10 }
    else { -1 }
}
pub open spec fn byte_at(text:Seq<u8>,i:int)->u8 {
    (16*nibble(text[2*i])+nibble(text[2*i+1])) as u8
}
pub open spec fn pair_ok(text:Seq<u8>,i:int)->bool {
    nibble(text[2*i])>=0 && nibble(text[2*i+1])>=0
}
pub open spec fn spelling(text:Seq<u8>,n:int)->bool {
    &&& text.len()==2*n
    &&& forall|i:int| 0<=i<n ==> #[trigger] pair_ok(text,i)
}
pub open spec fn signed_hex(text:Seq<u8>,bytes:Seq<u8>)->bool {
    &&& spelling(text,bytes.len() as int)
    &&& forall|i:int| 0<=i<bytes.len() ==> #[trigger] bytes[i]==byte_at(text,i)
}
pub proof fn unique_hex(text:Seq<u8>,a:Seq<u8>,b:Seq<u8>)
    requires signed_hex(text,a),signed_hex(text,b),
    ensures a==b,
{
    assert(a.len()==b.len());
    assert forall|i:int| 0<=i<a.len() implies a[i]==b[i] by {
        assert(a[i]==byte_at(text,i)); assert(b[i]==byte_at(text,i));
    }
    assert(a =~= b);
}

fn digit(c:u8)->(r:Option<u8>)
    ensures r.is_some()==(nibble(c)>=0),r matches Some(d) ==> d==nibble(c) && d<=15,
{
    if b'0'<=c && c<=b'9' {Some(c-b'0')}
    else if b'A'<=c && c<=b'F' {Some(c-b'A'+10)}
    else if b'a'<=c && c<=b'f' {Some(c-b'a'+10)}
    else {None}
}
pub fn hex<const N:usize>(s:&[u8])->(r:Option<[u8;N]>)
    requires N<=48,
    ensures r.is_some()==spelling(s@,N as int),
        r matches Some(bytes) ==> signed_hex(s@,bytes@),
{
    if s.len()!=2*N {return None;}
    let mut out=[0u8;N];
    let mut i=0;
    while i<N
        invariant N<=48, s@.len()==2*N, i<=N,
            forall|j:int| 0<=j<i ==> #[trigger] pair_ok(s@,j),
            forall|j:int| 0<=j<i ==> out@[j]==#[trigger] byte_at(s@,j),
        decreases N-i,
    {
        let Some(high)=digit(s[2*i]) else {proof{assert(!pair_ok(s@,i as int));assert(!spelling(s@,N as int));} return None;};
        let Some(low)=digit(s[2*i+1]) else {proof{assert(!pair_ok(s@,i as int));assert(!spelling(s@,N as int));} return None;};
        proof {assert(pair_ok(s@,i as int));assert(byte_at(s@,i as int)==16*high+low);}
        out[i]=16*high+low;
        i+=1;
    }
    proof {
        assert(spelling(s@,N as int));
        assert forall|j:int| 0<=j<N implies out@[j]==byte_at(s@,j) by {}
        assert(signed_hex(s@,out@));
    }
    Some(out)
}

pub open spec fn live_pcr(text:Seq<u8>)->bool {
    spelling(text,48) && exists|i:int| 0<=i<48 && #[trigger] byte_at(text,i)!=0
}
pub open spec fn valid(f:&Fields)->bool {
    f.version==1 && f.model_bytes==1_192_099_840
    && live_pcr(f.pcr0@) && live_pcr(f.pcr1@) && live_pcr(f.pcr2@)
    && spelling(f.executable@,32) && spelling(f.model@,32) && spelling(f.tokenizer@,32)
}
pub open spec fn corresponds<P:Hash>(f:&Fields,d:&Decoded)->bool {
    valid(f)
    && signed_hex(f.pcr0@,d.pcrs@[0]@) && signed_hex(f.pcr1@,d.pcrs@[1]@) && signed_hex(f.pcr2@,d.pcrs@[2]@)
    && signed_hex(f.executable@,d.deployment@[0]@) && signed_hex(f.model@,d.deployment@[1]@)
    && signed_hex(f.tokenizer@,d.deployment@[2]@)
    && d.measurement==P::sha256(att::measurement_bytes(d.pcrs))
    && d.deployment@[3]==P::sha256(preimage::configuration_input(16392,61440))
    && d.deployment_digest==P::sha256(preimage::deployment_input(&d.deployment))
}

fn live(text:&[u8],pcr:&[u8;48])->(r:bool)
    requires signed_hex(text@,pcr@),
    ensures r==live_pcr(text@),
{
    let r=doc::nonzero(pcr);
    proof {
        if r {let i=choose|i:int| 0<=i<48 && pcr@[i]!=0; assert(byte_at(text@,i)!=0);}
        if live_pcr(text@) {let i=choose|i:int| 0<=i<48 && byte_at(text@,i)!=0; assert(pcr@[i]!=0);}
    }
    r
}
pub fn decode<P:Hash>(hash:&P,fields:&Fields)->(r:Option<Decoded>)
    ensures r.is_some()==valid(fields),r matches Some(d) ==> corresponds::<P>(fields,&d),
{
    // CLIENT_POLICY_FIELDS
    // MANIFEST_FIELDS
    let measurement=hash.hash256(&att::measurement_preimage(&pcrs));
    let deployment_digest=hash.hash256(&preimage::deployment(&deployment));
    Some(Decoded{pcrs,deployment,measurement,deployment_digest})
}

// Explicit big-endian bytes shared with the service's normal configuration digest.
pub proof fn configuration_bytes()
    ensures preimage::configuration_input(16392,61440)
        ==preimage::CONFIGURATION@+preimage::NOISE@+seq![0u8,0,64,8,0,0,240,0],
{
    assert(((16392u32 >> 24) as u8)==0u8 && ((16392u32 >> 16) as u8)==0u8 && ((16392u32 >> 8) as u8)==64u8 && (16392u32 as u8)==8u8) by (bit_vector);
    assert(offer::word_bytes(16392) =~= seq![0u8,0,64,8]);
    assert(((61440u32 >> 24) as u8)==0u8 && ((61440u32 >> 16) as u8)==0u8 && ((61440u32 >> 8) as u8)==240u8 && (61440u32 as u8)==0u8) by (bit_vector);
    assert(offer::word_bytes(61440) =~= seq![0u8,0,240,0]);
    assert(preimage::configuration_input(16392,61440)
        =~= preimage::CONFIGURATION@+preimage::NOISE@+seq![0u8,0,64,8,0,0,240,0]);
}

pub fn verify_fields<P:Hash,N:Initiator>(authority:AtTime<P>,noise:N,raw_policy:&[u8],
    fields:&Fields,challenge:[u8;32],raw_offer:&[u8],local_first:&mut [u8;48])->(v:Option<Qualified>)
    ensures v matches Some(q) ==> {
        let r=q.receipt;let d=q.decoded;
        &&& corresponds::<P>(fields,&d)
        &&& r.version==1 && r.challenge==challenge && r.verification_time==authority.instant
        &&& r.policy_sha256==P::sha256(raw_policy@) && r.offer_sha256==P::sha256(raw_offer@)
        &&& r.max_request_bytes==16392 && r.max_response_bytes==61440 && r.responder_key@==raw_offer@.subrange(4,36)
        &&& d.deployment@[0]@==raw_offer@.subrange(36,68) && d.deployment@[1]@==raw_offer@.subrange(68,100)
        &&& d.deployment@[2]@==raw_offer@.subrange(100,132) && d.deployment@[3]@==raw_offer@.subrange(132,164)
        &&& d.deployment@[3]==N::digest(preimage::configuration_input(16392,61440))
        &&& approval::witness::<P,N>(&authority,&r,raw_offer@,d.pcrs,d.deployment)
    },
{
    let decoded=decode(&authority.primitives,fields)?;
    let receipt=approval::verify_decoded(authority,noise,raw_policy,challenge,raw_offer,
                                        &decoded.pcrs,&decoded.deployment,local_first)?;
    Some(Qualified{decoded,receipt})
}
}
