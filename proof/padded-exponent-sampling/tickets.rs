//! Independent raw tickets for initiator ephemeral, responder static and responder ephemeral.
use vstd::prelude::*;
use confined_boundary::{noise_encoding as enc,public_key_sampling as pk};
use crate::{experiment as e,finite,noise,probability::Population};
use noise::Secret;
verus! {
pub open spec fn width()->nat {finite::power(256,32)}
pub open spec fn word(i:nat)->Seq<u8> {finite::bytes(i,32)}
pub open spec fn exponent(i:nat)->nat {pk::index(enc::clamp_model(word(i)))}
pub open spec fn discarded(i:nat)->u8 {enc::removed_bits(word(i))}
pub open spec fn restore(x:nat,b:u8)->nat {finite::rank(enc::restore(pk::encode(x),b))}
pub proof fn forward(i:nat)
    requires i<width(),
    ensures exponent(i)<pk::alphabet(),discarded(i)<32,restore(exponent(i),discarded(i))==i,
        pk::encode(exponent(i))==enc::clamp_model(word(i)),
        pk::scalar(pk::encode(exponent(i)))==8*(pk::alphabet()+exponent(i)),
{
    finite::rank_roundtrip(i,32);enc::raw_seed_roundtrip(word(i));pk::encode_index(enc::clamp_model(word(i)));
}
pub proof fn inverse(x:nat,b:u8)
    requires x<pk::alphabet(),b<32,
    ensures restore(x,b)<width(),exponent(restore(x,b))==x,discarded(restore(x,b))==b,
{
    pk::decode_index(x);
    let s=pk::encode(x);enc::clamped_seed_roundtrip(s,b);let raw=enc::restore(s,b);
    finite::byte_roundtrip(raw);
}

pub type Public=spec_fn(Seq<u8>)->e::Point;
pub type Shared=spec_fn(Seq<u8>,e::Point)->e::Point;
pub open spec fn group(public:Public,shared:Shared,equivalent:spec_fn(e::Point,e::Point)->bool)->e::Group {
    e::Group{public:|x:nat|public(pk::encode(x)),dh:|x:nat,peer:e::Point|shared(pk::encode(x),peer),
        encode:|v:e::Point|v@,equivalent}
}
pub open spec fn sampler(p:Population,g:e::Group)->Population {
    Population{samples:width(),exponent:|i:nat|exponent(i),group:g,..p}
}
pub proof fn honest(p:Population,public:Public,shared:Shared,eq:spec_fn(e::Point,e::Point)->bool,
    initiator:nat,responder:nat,ephemeral:nat)
    requires initiator<width(),responder<width(),ephemeral<width(),
    ensures ({
        let g=group(public,shared,eq);let draw=sampler(p,g);
        let u=responder*width()+initiator;let setup=draw.setup(u);let powers=setup.public().names;
        let a=enc::clamp_model(word(initiator));let b=enc::clamp_model(word(responder));
        let r=enc::clamp_model(word(ephemeral));
        &&& u<draw.samples*draw.samples && powers==(public(a),public(b))
        &&& g.shared(setup.keys)==shared(a,public(b))
        &&& (g.public)(exponent(ephemeral))==public(r)
        &&& (g.dh)(exponent(ephemeral),powers.0)==shared(r,public(a))
    }),
{
    let draw=sampler(p,group(public,shared,eq));draw.independent(initiator,responder);
    forward(initiator);forward(responder);forward(ephemeral);
}
// Enumerate the third ticket in the public caller population independently of
// both challenge exponents. Retained private work may depend on that ticket.
pub open spec fn with_contexts(p:Population,g:e::Group)->Population {
    let q=sampler(p,g);
    Population{contexts:p.contexts*width(),weight:|i:nat|(p.weight)(i/width()),..q}
}
pub proof fn three(p:Population,g:e::Group,c:nat,client:nat,service:nat,ephemeral:nat)
    requires c<p.contexts,client<width(),service<width(),ephemeral<width(),
    ensures ({
        let q=with_contexts(p,g);let j=c*width()+ephemeral;let u=service*width()+client;
        &&& j<q.contexts && (q.weight)(j)==(p.weight)(c) && j%width()==ephemeral && j/width()==c
        &&& u<q.samples*q.samples && u%q.samples==client && u/q.samples==service
        &&& q.setup(u).keys==e::Secrets{a:exponent(client),b:exponent(service)}
    }),
{
    let w=width();let q=with_contexts(p,g);
    q.independent(client,service);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((c*w+ephemeral) as int,w as int,c as int,ephemeral as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((service*w+client) as int,w as int,service as int,client as int);
    assert(c*w+ephemeral<p.contexts*w) by(nonlinear_arith) requires c<p.contexts,ephemeral<w;
}
// The source returns exactly the generated secret and its public value. Its
// bytes identify a unique raw ticket; unsuccessful generation issues no pair.
pub fn generate<P:noise::Primitives>(p:&mut P)->(out:Option<(P::Secret,[u8;32])>)
    ensures out matches Some((secret,power)) ==> {
        let i=finite::rank(secret.view());
        &&& i<width() && word(i)==secret.view() && pk::encode(exponent(i))==enc::clamp_model(secret.view())
        &&& power@==P::public_model(secret.view())
    },
{
    let out=noise::generate_keypair(p);
    if let Some((ref secret,_))=out {
        let bytes=secret.bytes();
        proof {finite::byte_roundtrip(bytes@);forward(finite::rank(bytes@));}
    }
    out
}
}
