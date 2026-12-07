// Compose the raw observations at native decoder cuts with the production model.
use crate::{decoder_attention, decoder_cache as dc, decoder_model as dm, native_float as nf, transformer as tr, weights};
use vstd::prelude::*;

verus! {

// Arrays at each cut contain the actual machine words, including NaN payloads.
pub struct Header {
    pub hidden: Seq<f32>,
    pub cache: Seq<u32>,
    pub completed: int,
    pub pending: int,
}

pub struct AttentionReturn {
    pub key: Seq<f32>,
    pub value: Seq<f32>,
    pub output: Seq<f32>,
    pub cache: Seq<u32>,
}

pub open spec fn layer_weights(w: Seq<f32>, i: int) -> Seq<f32> {
    w.subrange(155582464 + i * 15730944, 155582464 + (i + 1) * 15730944)
}

pub open spec fn prefix(w: Seq<f32>, h: Header, i: int, pos: int, a: AttentionReturn) -> bool {
    let v = dm::split(layer_weights(w, i));
    let x = tr::norm_model(nf::canonical_seq(h.hidden), v.pre);
    let q = tr::head_model(weights::matrix_model(v.query, x), v.query_norm, pos);
    let k = tr::head_model(weights::matrix_model(v.key, x), v.key_norm, pos);
    let value = weights::matrix_model(v.value, x);
    a.key.len() == 1024 && a.value.len() == 1024
        && nf::canonical_seq(a.key) == k && nf::canonical_seq(a.value) == value
        && a.cache == h.cache + dc::kv_words(a.key, a.value)
        && nf::canonical_seq(a.output) == decoder_attention::attention_model(q, dc::canonical_cache(a.cache), i, pos)
}

pub open spec fn suffix(w: Seq<f32>, h: Header, i: int, pos: int, a: AttentionReturn, n: Header) -> bool {
    let v = dm::split(layer_weights(w, i));
    let residual = tr::add_model(nf::canonical_seq(h.hidden), weights::matrix_model(v.output, nf::canonical_seq(a.output)));
    let x = tr::norm_model(residual, v.post);
    let swiglu = tr::silu_model(weights::matrix_model(v.gate, x), weights::matrix_model(v.up, x));
    nf::canonical_seq(n.hidden) == tr::add_model(residual, weights::matrix_model(v.down, swiglu))
        && n.cache == a.cache
        && n.completed == if i == 27 {pos + 1} else {pos}
        && n.pending == if i == 27 {0} else {i + 1}
}

pub open spec fn step_cut(w: Seq<f32>, h: Seq<Header>, a: Seq<AttentionReturn>, i: int, pos: int) -> bool {
    prefix(w,h[i],i,pos,a[i]) && suffix(w,h[i],i,pos,a[i],h[i+1])
}

pub proof fn join_layer(w: Seq<f32>, h: Header, a: AttentionReturn, n: Header, i: int, pos: int)
    requires prefix(w,h,i,pos,a), suffix(w,h,i,pos,a,n),
    ensures
        nf::canonical_seq(n.hidden) == dm::layer(layer_weights(w,i),nf::canonical_seq(h.hidden),dc::canonical_cache(h.cache),i,pos).hidden,
        dc::canonical_cache(n.cache) == dm::layer(layer_weights(w,i),nf::canonical_seq(h.hidden),dc::canonical_cache(h.cache),i,pos).cache,
        n.cache.len() == h.cache.len() + 2048,
        forall|j: int| 0 <= j < h.cache.len() ==> #[trigger] n.cache[j] == h.cache[j],
{
    dc::canonical_cache_concat(h.cache, dc::kv_words(a.key, a.value));
    dc::canonical_pack(a.key, a.value);
    dc::canonical_words_normalize(a.key, a.value);
    reveal(dm::layer);
}

pub open spec fn initial(w: Seq<f32>, token: int, raw_prior: Seq<u32>, pos: int, h: Header) -> bool {
    nf::canonical_seq(h.hidden) == nf::canonical_seq(w.subrange(token*1024,(token+1)*1024))
        && h.cache == raw_prior && h.completed == pos && h.pending == 0
}

pub proof fn prefix_through(w: Seq<f32>, token: int, raw_prior: Seq<u32>, pos: int,
    h: Seq<Header>, a: Seq<AttentionReturn>, count: nat)
    requires count <= 28, h.len() == 29, a.len() == 28, initial(w,token,raw_prior,pos,h[0]),
        forall|i: int| 0 <= i < count ==> #[trigger] step_cut(w,h,a,i,pos),
    ensures nf::canonical_seq(h[count as int].hidden) == dm::layers(w,token,dc::canonical_cache(raw_prior),pos,count).hidden,
        dc::canonical_cache(h[count as int].cache) == dm::layers(w,token,dc::canonical_cache(raw_prior),pos,count).cache,
        h[count as int].cache.len() == raw_prior.len() + count * 2048,
        forall|j: int| 0 <= j < raw_prior.len() ==> #[trigger] h[count as int].cache[j] == raw_prior[j],
        h[count as int].completed == if count == 28 {pos+1} else {pos},
        h[count as int].pending == if count == 28 {0int} else {count as int},
    decreases count,
{
    if count == 0 {
        dm::layers_start(w,token,dc::canonical_cache(raw_prior),pos);
    } else {
        let i = count as int - 1;
        prefix_through(w,token,raw_prior,pos,h,a,i as nat);
        assert(step_cut(w,h,a,i,pos));
        join_layer(w,h[i],a[i],h[i+1],i,pos);
        dm::layers_next(w,token,dc::canonical_cache(raw_prior),pos,i as nat);
    }
}

pub open spec fn public_exit(w: Seq<f32>, h: Header, public_logits: Seq<f32>) -> bool {
    public_logits.len() == 151936 && public_logits == weights::matrix_model(w.subrange(0,155582464),
        tr::norm_model(nf::canonical_seq(h.hidden),w.subrange(596048896,596049920)))
}

pub proof fn successful_decoder(w: Seq<f32>, token: int, raw_prior: Seq<u32>, pos: int,
    h: Seq<Header>, a: Seq<AttentionReturn>, public_logits: Seq<f32>)
    requires 0 <= token < 151936, 0 <= pos < 2048, w.len() == 596049920,
        raw_prior.len() == pos*28*2048,
        h.len() == 29, a.len() == 28, initial(w,token,raw_prior,pos,h[0]),
        forall|i: int| 0 <= i < 28 ==> #[trigger] step_cut(w,h,a,i,pos),
        public_exit(w,h[28],public_logits),
    ensures public_logits == dm::logits(w,token,dc::canonical_cache(raw_prior),pos),
        public_logits.len() == 151936,
        forall|j: int| 0 <= j < 151936 ==>
            f32_to_bits(#[trigger] public_logits[j]) == f32_to_bits(dm::logits(w,token,dc::canonical_cache(raw_prior),pos)[j]),
        dc::canonical_cache(h[28].cache) == dm::layers(w,token,dc::canonical_cache(raw_prior),pos,28).cache,
        h[28].cache.len() == (pos+1)*28*2048,
        forall|j: int| 0 <= j < raw_prior.len() ==> #[trigger] h[28].cache[j] == raw_prior[j],
        h[28].completed == pos+1, h[28].pending == 0,
{
    prefix_through(w,token,raw_prior,pos,h,a,28);
    reveal(dm::logits);
}

} // verus!
