use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::{attestation_acceptance as att, nitro_client::Initiator, offer_policy_fields as cfg,
    offer_qualification as approval, preimage, release_policy_wire as wire};
use att::Primitives as Hash;

verus! {
pub open spec fn identity(d:cfg::Decoded)->wire::Fields {
    wire::Fields { executable:d.deployment[0], model:d.deployment[1], tokenizer:d.deployment[2], pcrs:d.pcrs }
}
pub open spec fn nonzero(row:[u8;48])->bool {
    exists|k:int| 0<=k<48 && #[trigger] row[k]!=0
}
pub open spec fn enabled(f:wire::Fields)->bool {
    forall|j:int| 0<=j<3 ==> nonzero(#[trigger] f.pcrs[j])
}
pub open spec fn accepted_policy(raw:Seq<u8>)->bool {
    exists|f:wire::Fields| raw==#[trigger] wire::wire(f) && enabled(f)
}
pub open spec fn selected<P:Hash>(raw:Seq<u8>,d:cfg::Decoded)->bool {
    &&& raw==wire::wire(identity(d)) && enabled(identity(d))
    &&& d.measurement==P::sha256(att::measurement_bytes(d.pcrs))
    &&& d.deployment[3]==P::sha256(preimage::configuration_input(16392,61440))
    &&& d.deployment_digest==P::sha256(preimage::deployment_input(&d.deployment))
}

proof fn digit_value(n:int) requires 0<=n<16, ensures cfg::nibble(wire::digit(n))==n, {}
proof fn hex_roundtrip(xs:Seq<u8>)
    ensures cfg::signed_hex(wire::hex(xs),xs),
{
    let text=wire::hex(xs);
    assert forall|k:int| 0<=k<xs.len() implies
        cfg::nibble(#[trigger] text[2*k])==(xs[k] as int)/16 &&
        cfg::nibble(#[trigger] text[2*k+1])==(xs[k] as int)%16 &&
        cfg::byte_at(text,k)==xs[k] by {
        wire::hex_pair(xs,k);
        digit_value((xs[k] as int)/16);
        digit_value((xs[k] as int)%16);
    }
}
pub open spec fn text(t:&cfg::Fields,i:int)->Seq<u8> {
    if i==0 {t.executable@} else if i==1 {t.model@} else if i==2 {t.tokenizer@}
    else if i==3 {t.pcr0@} else if i==4 {t.pcr1@} else {t.pcr2@}
}
fn slices(raw:&[u8])->(t:cfg::Fields<'_>)
    requires raw.len()==675,
    ensures t.version==1,t.model_bytes==1192099840,
        forall|i:int| 0<=i<6 ==> #[trigger] text(&t,i)==raw@.subrange(wire::start(i),wire::end(i)),
{
    let t=cfg::Fields {version:1,model_bytes:1192099840,
        executable:slice_subrange(raw,62,126),model:slice_subrange(raw,150,214),
        tokenizer:slice_subrange(raw,242,306),pcr0:slice_subrange(raw,355,451),
        pcr1:slice_subrange(raw,465,561),pcr2:slice_subrange(raw,575,671)};
    assert forall|i:int| 0<=i<6 implies #[trigger] text(&t,i)==raw@.subrange(wire::start(i),wire::end(i))
        by { if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else if i==4 {} else {} }
    t
}

proof fn fields_at(raw:Seq<u8>,target:wire::Fields,t:&cfg::Fields)
    requires raw==wire::wire(target), enabled(target), t.version==1,t.model_bytes==1192099840,
        forall|i:int| 0<=i<6 ==> #[trigger] text(t,i)==raw.subrange(wire::start(i),wire::end(i)),
    ensures cfg::valid(t),
        forall|i:int| 0<=i<6 ==> cfg::signed_hex(#[trigger] text(t,i), wire::field(target,i)),
{
    assert forall|i:int| 0<=i<6 implies cfg::signed_hex(#[trigger] text(t,i),wire::field(target,i)) by {
        wire::project(raw,target,i);
        hex_roundtrip(wire::field(target,i));
    }
    assert forall|j:int| 0<=j<3 implies cfg::live_pcr(#[trigger] text(t,3+j)) by {
        assert(nonzero(target.pcrs[j]));
        let k=choose|k:int| 0<=k<48 && #[trigger] target.pcrs[j][k]!=0;
        assert(wire::field(target,3+j)==target.pcrs[j]@) by { if j==0 {} else if j==1 {} else {} }
        assert(cfg::byte_at(text(t,3+j),k)==target.pcrs[j][k]);
    }
    assert(cfg::live_pcr(text(t,3))); assert(cfg::live_pcr(text(t,4))); assert(cfg::live_pcr(text(t,5)));
    assert(cfg::spelling(text(t,0),32)); assert(cfg::spelling(text(t,1),32)); assert(cfg::spelling(text(t,2),32));
}

proof fn joined<P:Hash>(t:&cfg::Fields,d:&cfg::Decoded)
    requires cfg::corresponds::<P>(t,d),
    ensures enabled(identity(*d)),
        forall|i:int| 0<=i<6 ==> cfg::signed_hex(#[trigger] text(t,i),wire::field(identity(*d),i)),
{
    assert forall|i:int| 0<=i<6 implies cfg::signed_hex(#[trigger] text(t,i),wire::field(identity(*d),i))
        by { if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else if i==4 {} else {} }
    assert forall|j:int| 0<=j<3 implies nonzero(#[trigger] identity(*d).pcrs[j]) by {
        assert(cfg::live_pcr(text(t,3+j))) by { if j==0 {} else if j==1 {} else {} }
        let k=choose|k:int| 0<=k<48 && #[trigger] cfg::byte_at(text(t,3+j),k)!=0;
        assert(wire::field(identity(*d),3+j)==d.pcrs[j]@) by { if j==0 {} else if j==1 {} else {} }
        assert(d.pcrs[j][k]==cfg::byte_at(text(t,3+j),k));
    }
}

pub open spec fn at_positions(raw:Seq<u8>, t:&cfg::Fields)->bool {
    t.version==1 && t.model_bytes==1192099840 &&
        forall|i:int| 0<=i<6 ==> #[trigger] text(t,i)==raw.subrange(wire::start(i),wire::end(i))
}

proof fn known_length(raw:Seq<u8>)
    requires accepted_policy(raw), ensures raw.len()==675,
{
    let target=choose|f:wire::Fields| raw==#[trigger] wire::wire(f) && enabled(f);
    wire::project(raw,target,0);
}

proof fn well_formed(raw:Seq<u8>, t:&cfg::Fields)
    requires accepted_policy(raw), at_positions(raw,t),
    ensures cfg::valid(t),
{
    let target=choose|f:wire::Fields| raw==#[trigger] wire::wire(f) && enabled(f);
    fields_at(raw,target,t);
}

proof fn same_bytes<const N:usize>(t:Seq<u8>,a:[u8;N],b:[u8;N])
    requires cfg::signed_hex(t,a@),cfg::signed_hex(t,b@),
    ensures a==b,
{
    cfg::unique_hex(t,a@,b@);
    assert(a =~= b);
}

proof fn same_values<P:Hash>(t:&cfg::Fields,d:&cfg::Decoded,target:wire::Fields)
    requires cfg::corresponds::<P>(t,d),
        forall|i:int| 0<=i<6 ==> cfg::signed_hex(#[trigger] text(t,i),wire::field(target,i)),
    ensures identity(*d)==target,
{
    assert(cfg::signed_hex(text(t,0),wire::field(target,0)));
    same_bytes(t.executable@,d.deployment[0],target.executable);
    assert(cfg::signed_hex(text(t,1),wire::field(target,1)));
    same_bytes(t.model@,d.deployment[1],target.model);
    assert(cfg::signed_hex(text(t,2),wire::field(target,2)));
    same_bytes(t.tokenizer@,d.deployment[2],target.tokenizer);
    assert(cfg::signed_hex(text(t,3),wire::field(target,3)));
    same_bytes(t.pcr0@,d.pcrs[0],target.pcrs[0]);
    assert(cfg::signed_hex(text(t,4),wire::field(target,4)));
    same_bytes(t.pcr1@,d.pcrs[1],target.pcrs[1]);
    assert(cfg::signed_hex(text(t,5),wire::field(target,5)));
    same_bytes(t.pcr2@,d.pcrs[2],target.pcrs[2]);
    assert(d.pcrs =~= target.pcrs) by {
        assert forall|j:int| 0<=j<3 implies #[trigger] d.pcrs[j]==target.pcrs[j] by {
            if j==0 {} else if j==1 {} else {}
        }
    }
}

proof fn reconstructed<P:Hash>(raw:Seq<u8>, t:&cfg::Fields,d:&cfg::Decoded)
    requires accepted_policy(raw),at_positions(raw,t),cfg::corresponds::<P>(t,d),
    ensures raw==wire::wire(identity(*d)),
{
    let target=choose|f:wire::Fields| raw==#[trigger] wire::wire(f) && enabled(f);
    fields_at(raw,target,t);
    same_values::<P>(t,d,target);
}

pub fn unpack<P:Hash>(hash:&P, raw:&[u8])->(out:Option<cfg::Decoded>)
    ensures out.is_some()==accepted_policy(raw@),
        out matches Some(d) ==> selected::<P>(raw@,d),
{
    if raw.len()!=675 {
        proof { if accepted_policy(raw@) { known_length(raw@); } }
        return None;
    }
    let t=slices(raw);
    proof { if accepted_policy(raw@) { well_formed(raw@,&t); } }
    let d=cfg::decode(hash,&t)?;
    let f=wire::Fields {executable:d.deployment[0],model:d.deployment[1],tokenizer:d.deployment[2],pcrs:d.pcrs};
    proof {
        joined::<P>(&t,&d);
        if accepted_policy(raw@) { reconstructed::<P>(raw@,&t,&d); }
    }
    if !wire::recognizes(raw,&f) {return None;}
    assert(raw@==wire::wire(f) && enabled(f));
    Some(d)
}

// The release validator authenticates a digest of the operator's policy. An
// unequal deployment identity at that digest exhibits distinct SHA-256 inputs.
pub proof fn signed_release<P:Hash,N:Initiator>(authority:&approval::AtTime<P>, receipt:&approval::Receipt,
    raw:Seq<u8>,offer:Seq<u8>,d:cfg::Decoded,signed:Seq<u8>,approved:wire::Fields)
    requires selected::<P>(raw,d), signed==wire::wire(approved),
        receipt.policy_sha256==P::sha256(raw), receipt.policy_sha256==P::sha256(signed),
        approval::witness::<P,N>(authority,receipt,offer,d.pcrs,d.deployment),
    ensures ({
        let collision=raw!=signed && P::sha256(raw)==P::sha256(signed);
        let authorized=[approved.executable,approved.model,approved.tokenizer,
                        P::sha256(preimage::configuration_input(16392,61440))];
        &&& identity(d)==approved || collision
        &&& approval::witness::<P,N>(authority,receipt,offer,approved.pcrs,authorized) || collision
    }),
{
    if raw==signed { wire::injective(identity(d),approved); assert(d.deployment =~=
        [approved.executable,approved.model,approved.tokenizer,P::sha256(preimage::configuration_input(16392,61440))]); }
}

// The caller supplies policy bytes, never decoded fields or a second policy object.
pub fn verify_raw<P:Hash,N:Initiator>(authority:approval::AtTime<P>, noise:N,raw_policy:&[u8],
    challenge:[u8;32],raw_offer:&[u8],local_first:&mut [u8;48])->(out:Option<cfg::Qualified>)
    ensures out matches Some(q) ==> {
        let r=q.receipt; let d=q.decoded;
        &&& selected::<P>(raw_policy@,d)
        &&& r.version==1 && r.challenge==challenge && r.verification_time==authority.instant
        &&& r.policy_sha256==P::sha256(raw_policy@) && r.offer_sha256==P::sha256(raw_offer@)
        &&& r.responder_key@==raw_offer@.subrange(4,36)
        &&& r.max_request_bytes==16392 && r.max_response_bytes==61440
        &&& d.deployment[0]@==raw_offer@.subrange(36,68) && d.deployment[1]@==raw_offer@.subrange(68,100)
        &&& d.deployment[2]@==raw_offer@.subrange(100,132) && d.deployment[3]@==raw_offer@.subrange(132,164)
        &&& d.deployment[3]==N::digest(preimage::configuration_input(r.max_request_bytes,r.max_response_bytes))
        &&& approval::witness::<P,N>(&authority,&r,raw_offer@,d.pcrs,d.deployment)
    },
{
    let d=unpack(&authority.primitives,raw_policy)?;
    let receipt=approval::verify_decoded(authority,noise,raw_policy,challenge,raw_offer,&d.pcrs,&d.deployment,local_first)?;
    Some(cfg::Qualified { decoded:d,receipt })
}
}
