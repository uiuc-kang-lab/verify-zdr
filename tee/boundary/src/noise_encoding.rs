//! Byte framing and algebraic relation between checked NK transitions and an
//! independent expression of the protocol operations. This proves local
//! representation/scheduling facts; it does not prove the native primitives or
//! translate CryptoVerif's type/distribution semantics into Rust automatically.
use vstd::prelude::*;
use crate::noise_nk::{self,Primitives};
verus! {
/// A Noise NK packet has exactly one 32-byte public key and one 16-byte tag.
pub proof fn packet_roundtrip(public:Seq<u8>,tag:Seq<u8>)
    requires public.len()==32,tag.len()==16,
    ensures (public+tag).len()==48,(public+tag).take(32)==public,
        (public+tag).subrange(32,48)==tag,
{
    assert((public+tag).take(32) =~= public);
    assert((public+tag).subrange(32,48) =~= tag);
}
pub proof fn packet_injective(public:Seq<u8>,tag:Seq<u8>,other_public:Seq<u8>,other_tag:Seq<u8>)
    requires public.len()==32,tag.len()==16,other_public.len()==32,other_tag.len()==16,
        public+tag==other_public+other_tag,
    ensures public==other_public,tag==other_tag,
{
    packet_roundtrip(public,tag);packet_roundtrip(other_public,other_tag);
}
/// Hash inputs used by mix_hash have a fixed 32-byte left component. There is
/// no ambiguity between that component and the variable-length right input.
pub proof fn hash_input_injective(h:Seq<u8>,value:Seq<u8>,other_h:Seq<u8>,other_value:Seq<u8>)
    requires h.len()==32,other_h.len()==32,h+value==other_h+other_value,
    ensures h==other_h,value==other_value,
{
    assert((h+value).take(32) =~= h);
    assert((other_h+other_value).take(32) =~= other_h);
    assert((h+value).skip(32) =~= value);
    assert((other_h+other_value).skip(32) =~= other_value);
}

/// This expression follows Extract then Expand(1), Expand(previous || 2),
/// independent of the executable HKDF helper's implementation.
pub open spec fn derive<P:Primitives>(salt:Seq<u8>,input:Seq<u8>)->(Seq<u8>,Seq<u8>) {
    let extracted=P::sha(noise_nk::pad(salt,0x5c)+P::sha(noise_nk::pad(salt,0x36)+input));
    let first=P::sha(noise_nk::pad(extracted,0x5c)+P::sha(noise_nk::pad(extracted,0x36)+seq![1u8]));
    let second=P::sha(noise_nk::pad(extracted,0x5c)+P::sha(noise_nk::pad(extracted,0x36)+(first+seq![2u8])));
    (first,second)
}
pub proof fn hkdf_expression<P:Primitives>(salt:Seq<u8>,input:Seq<u8>)
    ensures derive::<P>(salt,input).0==noise_nk::hkdf_first::<P>(salt,input),
        derive::<P>(salt,input).1==noise_nk::hkdf_second::<P>(salt,input),
{
    let first=noise_nk::hkdf_first::<P>(salt,input);
    assert(first+seq![2u8] =~= first.push(2u8));
}

pub struct Written {pub packet:Seq<u8>,pub chaining:Seq<u8>,pub transcript:Seq<u8>}
pub open spec fn prepare<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,peer:Seq<u8>)->Option<Written> {
    match P::dh_model(secret,peer) {
        Some(shared)=> if exists|i:int| 0<=i<32 && shared[i]!=0 {
            let public=P::public_model(secret);
            let mixed=P::sha(h+public);
            let pair=derive::<P>(ck,shared);
            let tag=P::seal_model(pair.1,0,mixed,Seq::empty());
            Some(Written {packet:public+tag,chaining:pair.0,transcript:P::sha(mixed+tag)})
        } else {None},
        None=>None,
    }
}
pub proof fn emitted_packet_refines_schedule<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,peer:Seq<u8>,packet:Seq<u8>,nextck:Seq<u8>,nexth:Seq<u8>)
    requires noise_nk::write_relation::<P>(ck,h,secret,peer,packet,nextck,nexth),
        P::public_model(secret).len()==32,packet.len()==48,
    ensures prepare::<P>(ck,h,secret,peer) is Some,
        prepare::<P>(ck,h,secret,peer)->Some_0.packet==packet,
        prepare::<P>(ck,h,secret,peer)->Some_0.chaining==nextck,
        prepare::<P>(ck,h,secret,peer)->Some_0.transcript==nexth,
{
    let shared=choose|shared:Seq<u8>| P::dh_model(secret,peer)==Some(shared)
      && (exists|i:int| 0<=i<32 && shared[i]!=0)
      && nextck==noise_nk::hkdf_first::<P>(ck,shared)
      && packet==P::public_model(secret)+P::seal_model(noise_nk::hkdf_second::<P>(ck,shared),0,P::sha(h+P::public_model(secret)),Seq::empty())
      && nexth==P::sha(P::sha(h+P::public_model(secret))+packet.subrange(32,48));
    hkdf_expression::<P>(ck,shared);
    let tag=P::seal_model(derive::<P>(ck,shared).1,0,P::sha(h+P::public_model(secret)),Seq::empty());
    packet_roundtrip(P::public_model(secret),tag);
}

pub open spec fn process<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,packet:Seq<u8>)->Option<(Seq<u8>,Seq<u8>)> {
    if packet.len()!=48 {None} else {
        match P::dh_model(secret,packet.take(32)) {
            Some(shared)=> if exists|i:int| 0<=i<32 && shared[i]!=0 {
                let mixed=P::sha(h+packet.take(32)); let pair=derive::<P>(ck,shared);
                if P::open_model(pair.1,0,mixed,packet.skip(32))==Some(Seq::empty()) {
                    Some((pair.0,P::sha(mixed+packet.skip(32))))
                } else {None}
            } else {None},
            None=>None,
        }
    }
}
pub proof fn received_packet_refines_schedule<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,packet:Seq<u8>,nextck:Seq<u8>,nexth:Seq<u8>)
    requires noise_nk::read_relation::<P>(ck,h,secret,packet,nextck,nexth),
    ensures process::<P>(ck,h,secret,packet)==Some((nextck,nexth)),
{
    let shared=choose|shared:Seq<u8>| P::dh_model(secret,packet.take(32))==Some(shared)
      && (exists|i:int| 0<=i<32 && shared[i]!=0)
      && nextck==noise_nk::hkdf_first::<P>(ck,shared)
      && P::open_model(noise_nk::hkdf_second::<P>(ck,shared),0,P::sha(h+packet.take(32)),packet.subrange(32,48))==Some(Seq::empty())
      && nexth==P::sha(P::sha(h+packet.take(32))+packet.subrange(32,48));
    hkdf_expression::<P>(ck,shared);
    assert(packet.skip(32) =~= packet.subrange(32,48));
}
/// Split uses only ck. Transcript-only updates commute with it; no equality
/// between secret-dependent hash outputs is needed for this reordering.
pub open spec fn split_expression<P:Primitives>(ck:Seq<u8>,h:Seq<u8>)->(Seq<u8>,Seq<u8>) {
    derive::<P>(ck,Seq::empty())
}
pub proof fn split_commutes_with_transcript<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,ciphertext:Seq<u8>)
    ensures split_expression::<P>(ck,h)==split_expression::<P>(ck,P::sha(h+ciphertext)),
        split_expression::<P>(ck,h).0==noise_nk::hkdf_first::<P>(ck,Seq::empty()),
        split_expression::<P>(ck,h).1==noise_nk::hkdf_second::<P>(ck,Seq::empty()),
{hkdf_expression::<P>(ck,Seq::empty());}


/// Exact X25519 clamping in executable source. Only five seed bits are
/// discarded: low bits 0..2 and high-byte bits 6..7.
pub open spec fn clamp_model(seed:Seq<u8>)->Seq<u8> {
    seed.update(0,seed[0]&248u8).update(31,(seed[31]&127u8)|64u8)
}
pub open spec fn clamped(seed:Seq<u8>)->bool {
    seed.len()==32 && seed[0]&7u8==0 && seed[31]&192u8==64u8
}
pub fn clamp(seed:&[u8;32])->(out:[u8;32])
    ensures out@==clamp_model(seed@),clamped(out@),
{
    let mut out=*seed;
    out[0]&=248;out[31]=(out[31]&127)|64;
    proof {
        let low=seed@[0];let high=seed@[31];
        assert((low&248u8)&7u8==0u8) by(bit_vector);
        assert(((high&127u8)|64u8)&192u8==64u8) by(bit_vector);
    }
    out
}
pub open spec fn removed_bits(seed:Seq<u8>)->u8 {
    (seed[0]&7u8)|((seed[31]>>6u8)<<3u8)
}
pub open spec fn restore(seed:Seq<u8>,bits:u8)->Seq<u8> {
    seed.update(0,(seed[0]&248u8)|(bits&7u8)).update(31,(seed[31]&63u8)|((bits>>3u8)<<6u8))
}
/// Bijection between 32-byte raw seeds and (clamped seeds, five removed bits).
/// Every clamped seed therefore has exactly 32 raw preimages; under uniform
/// raw seeds this is the equal-preimage argument used by DH_clamp's reduction.
pub proof fn raw_seed_roundtrip(seed:Seq<u8>)
    requires seed.len()==32,
    ensures removed_bits(seed)<32,
        clamped(clamp_model(seed)),restore(clamp_model(seed),removed_bits(seed))==seed,
{
    let low=seed[0];let high=seed[31];
    assert(((low&7u8)|((high>>6u8)<<3u8))<32u8) by(bit_vector);
    assert((low&248u8)&7u8==0u8) by(bit_vector);
    assert(((high&127u8)|64u8)&192u8==64u8) by(bit_vector);
    assert(((low&248u8)&248u8)|(((low&7u8)|((high>>6u8)<<3u8))&7u8)==low) by(bit_vector);
    assert((((high&127u8)|64u8)&63u8)|((((low&7u8)|((high>>6u8)<<3u8))>>3u8)<<6u8)==high) by(bit_vector);
    assert(restore(clamp_model(seed),removed_bits(seed)) =~= seed);
}
pub proof fn clamped_seed_roundtrip(seed:Seq<u8>,bits:u8)
    requires clamped(seed),bits<32,
    ensures clamp_model(restore(seed,bits))==seed,removed_bits(restore(seed,bits))==bits,
{
    let low=seed[0];let high=seed[31];
    assert(low&7u8==0 && high&192u8==64);
    assert(((low&248u8)|(bits&7u8))&248u8==low) by(bit_vector)
        requires low&7u8==0;
    assert((((high&63u8)|((bits>>3u8)<<6u8))&127u8)|64u8==high) by(bit_vector)
        requires high&192u8==64,bits<32;
    assert((((low&248u8)|(bits&7u8))&7u8)|((((high&63u8)|((bits>>3u8)<<6u8))>>6u8)<<3u8)==bits) by(bit_vector)
        requires bits<32;
    assert(clamp_model(restore(seed,bits)) =~= seed);
}
pub proof fn clamp_idempotent(seed:Seq<u8>)
    requires seed.len()==32,
    ensures clamp_model(clamp_model(seed))==clamp_model(seed),
{
    raw_seed_roundtrip(seed);
    let c=clamp_model(seed);let low=c[0];let high=c[31];
    assert(low&248u8==low) by(bit_vector) requires low&7u8==0;
    assert((high&127u8)|64u8==high) by(bit_vector) requires high&192u8==64;
    assert(clamp_model(c) =~= c);
}
}
