//! Pure dependency model for the production Qwen decoder.
//! Values identify this implementation's operation order; this is not a proof
//! of approximation error relative to real-valued transformer equations.
use vstd::prelude::*;
use crate::native_float as nf;
use crate::transformer as tr;
#[cfg(verus_keep_ghost)]
use crate::weights::matrix_model;
#[cfg(verus_keep_ghost)]
use crate::decoder_cache::{canonical_words, canonical_cache};

verus! {

pub struct LayerWeights {
    pub pre: Seq<f32>, pub query: Seq<f32>, pub key: Seq<f32>, pub value: Seq<f32>,
    pub output: Seq<f32>, pub query_norm: Seq<f32>, pub key_norm: Seq<f32>,
    pub post: Seq<f32>, pub gate: Seq<f32>, pub up: Seq<f32>, pub down: Seq<f32>,
}

pub open spec fn split(w: Seq<f32>) -> LayerWeights {
    let a = 1024int;
    let b = a + 2048 * 1024;
    let c = b + 1024 * 1024;
    let d = c + 1024 * 1024;
    let e = d + 1024 * 2048;
    let f = e + 128;
    let g = f + 128;
    let h = g + 1024;
    let i = h + 3072 * 1024;
    let j = i + 3072 * 1024;
    let k = j + 1024 * 3072;
    LayerWeights { pre: w.subrange(0,a), query:w.subrange(a,b), key:w.subrange(b,c),
        value:w.subrange(c,d), output:w.subrange(d,e), query_norm:w.subrange(e,f),
        key_norm:w.subrange(f,g), post:w.subrange(g,h), gate:w.subrange(h,i),
        up:w.subrange(i,j), down:w.subrange(j,k) }
}

pub struct LayerResult { pub hidden: Seq<f32>, pub cache: Seq<u32> }

#[verifier::opaque]
pub open spec fn layer(w: Seq<f32>, x: Seq<f32>, cache: Seq<u32>, index: int, position: int) -> LayerResult {
    let w = split(w);
    let normalized = tr::norm_model(x, w.pre);
    let q = tr::head_model(matrix_model(w.query, normalized), w.query_norm, position);
    let k = tr::head_model(matrix_model(w.key, normalized), w.key_norm, position);
    let v = matrix_model(w.value, normalized);
    let cache = cache + canonical_words(k + v);
    let attention = crate::decoder_attention::attention_model(q, cache, index, position);
    let residual = tr::add_model(x, matrix_model(w.output, attention));
    let normalized = tr::norm_model(residual, w.post);
    let gate = tr::silu_model(matrix_model(w.gate, normalized), matrix_model(w.up, normalized));
    LayerResult { hidden: tr::add_model(residual, matrix_model(w.down, gate)), cache }
}

#[verifier::opaque]
pub open spec fn layers(weights: Seq<f32>, token: int, cache: Seq<u32>, position: int, count: nat) -> LayerResult
    decreases count,
{
    if count == 0 {
        LayerResult { hidden: nf::canonical_seq(weights.subrange(token * 1024, (token + 1) * 1024)), cache }
    } else {
        let previous = layers(weights, token, cache, position, (count - 1) as nat);
        let start = 155582464 + (count - 1) * 15730944;
        layer(weights.subrange(start, start + 15730944), previous.hidden, previous.cache, count as int - 1, position)
    }
}

#[verifier::opaque]
pub open spec fn logits(weights: Seq<f32>, token: int, cache: Seq<u32>, position: int) -> Seq<f32> {
    let done = layers(weights, token, cache, position, 28);
    matrix_model(weights.subrange(0, 155582464),
        tr::norm_model(done.hidden, weights.subrange(596048896, 596049920)))
}

pub proof fn layers_start(weights: Seq<f32>, token: int, cache: Seq<u32>, position: int)
    ensures layers(weights, token, cache, position, 0).hidden == nf::canonical_seq(weights.subrange(token * 1024, (token + 1) * 1024)),
        layers(weights, token, cache, position, 0).cache == cache,
{ reveal(layers); }

pub proof fn layers_next(weights: Seq<f32>, token: int, cache: Seq<u32>, position: int, count: nat)
    ensures layers(weights, token, cache, position, count + 1) == layer(
        weights.subrange(155582464 + count as int * 15730944, 155582464 + (count as int + 1) * 15730944),
        layers(weights, token, cache, position, count).hidden,
        layers(weights, token, cache, position, count).cache, count as int, position),
{ reveal(layers); }

/// Equal current inputs imply equal abstract output and next-cache state, even
/// if the callers' prior scratch buffers and NaN payloads differ.
pub proof fn request_deterministic(weights: Seq<f32>, token: int, left: Seq<u32>, right: Seq<u32>, position: int)
    requires canonical_cache(left) == canonical_cache(right),
    ensures logits(weights, token, canonical_cache(left), position)
            == logits(weights, token, canonical_cache(right), position),
        layers(weights, token, canonical_cache(left), position, 28)
            == layers(weights, token, canonical_cache(right), position, 28),
{}

}
