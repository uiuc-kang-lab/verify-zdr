//! Allocation-free Qwen3-0.6B decoder using verified request-local KV storage.
//! Arithmetic dependence is conditional on the explicit native float model.
//! Native FP32, scalar kernels; no I/O or tokenizer in this module.
use crate::layered_cache::LayeredCache;
use crate::qwen3::*;
use crate::weights::Weights;
use vstd::prelude::*;
use crate::transformer::{norm, head_norm_rope};
#[cfg(verus_keep_ghost)]
use crate::{decoder_model as dm, native_float as nf, decoder_cache::canonical_cache};

verus! {
const Q: usize = QUERY_HEADS * HEAD_DIM;
const K: usize = KV_HEADS * HEAD_DIM;
const EMB: usize = VOCAB * HIDDEN;
const PER_LAYER: usize =
    2 * HIDDEN + 2 * HEAD_DIM + 2 * Q * HIDDEN + 2 * K * HIDDEN + 3 * INTERMEDIATE * HIDDEN;

#[derive(Debug, PartialEq, Eq)]
pub enum DecodeError {
    Weights,
    Cache,
    Context,
    Token,
    Output,
}

/// Exact immutable BF16 byte interpretation used by the constructor and every
/// subsequent model read. Digest authentication of these bytes belongs to the
/// measured loader / SHA-256 assumption, not to this constructor.
pub open spec fn bf16_weights(bytes:Seq<u8>)->Seq<f32> {
    Seq::new((bytes.len()/2) as nat,|i:int| crate::weights::from_word(
        ((bytes[2*i] as u32)<<16)|((bytes[2*i+1] as u32)<<24)))
}

pub struct Decoder<'a> {
    weights: Weights<'a>,
    cache: LayeredCache<'a>,
    capacity: usize,
    x: [f32; HIDDEN],
    norm: [f32; HIDDEN],
    q: [f32; Q],
    k: [f32; K],
    v: [f32; K],
    attention: [f32; Q],
    projected: [f32; HIDDEN],
    gate: [f32; INTERMEDIATE],
    up: [f32; INTERMEDIATE],
    scores: [f32; CONTEXT],
}

fn matvec(w: Weights<'_>, x: &[f32], y: &mut [f32])
    requires crate::native_float::native_model(), x.len() > 0, x.len() % 8 == 0,
        w.count() == x.len() as int * old(y).len(),
    ensures final(y).len() == old(y).len(),
        crate::native_float::canonical_seq(final(y)@) == crate::weights::matrix_model(w.values(), crate::native_float::canonical_seq(x@)),
        forall|i: int| 0 <= i < final(y).len() ==> crate::native_float::canonical(#[trigger] final(y)@[i])
            == crate::weights::matrix(w.values(), x@, i),
{
    w.matvec(x, y);
}
impl<'a> Decoder<'a> {
    pub closed spec fn valid(&self) -> bool {
        self.weights.count() == PARAMETERS && self.cache.valid() && self.cache.is_active()
        && self.cache.layer_count() == LAYERS && self.cache.record_words() == 2 * K
        && self.cache.position_capacity() == self.capacity && 0 < self.capacity <= CONTEXT
        && self.cache.pending_layer() == 0
        && self.cache.written().len() == self.cache.completed_positions() * LAYERS * (2 * K)
    }
    pub closed spec fn model_weights(&self) -> Seq<f32> { self.weights.values() }
    pub closed spec fn written(&self) -> Seq<u32> { self.cache.written() }
    pub closed spec fn position(&self) -> int { self.cache.completed_positions() }
    pub closed spec fn limit(&self) -> int { self.capacity as int }

    pub fn new(
        weights: &'a [f32],
        cache: &'a mut [u32],
        capacity: usize,
    ) -> (result: Result<Self, DecodeError>)
        ensures match result { Ok(d) => d.valid() && d.position() == 0 && d.limit() == capacity
            && d.model_weights()==Weights::Native(weights).values(),Err(_)=>true },
    {
        Self::with_weights(Weights::Native(weights), cache, capacity)
    }
    /// Borrows exact little-endian FP32 bytes directly; no expansion or alignment cast.
    pub fn from_le_bytes(
        weights: &'a [u8],
        cache: &'a mut [u32],
        capacity: usize,
    ) -> (result: Result<Self, DecodeError>)
        ensures match result { Ok(d) => d.valid() && d.position() == 0 && d.limit() == capacity
            && d.model_weights()==Weights::LittleEndian(weights).values(),Err(_)=>true },
    {
        if weights.len() != WEIGHT_BYTES_F32 {
            return Err(DecodeError::Weights);
        }
        Self::with_weights(Weights::LittleEndian(weights), cache, capacity)
    }
    /// Borrows original little-endian BF16 checkpoint bytes without heap expansion.
    ///
    /// Each weight is expanded exactly to FP32 when read. Activations, caches,
    /// multiplication, and accumulation remain FP32. A checkpoint exported by
    /// the packaging tool reproduces the original FP32-expanded weight values;
    /// this constructor checks length, not checkpoint identity or provenance.
    pub fn from_bf16_bytes(
        weights: &'a [u8],
        cache: &'a mut [u32],
        capacity: usize,
    ) -> (result: Result<Self, DecodeError>)
        ensures result.is_ok() == (weights.len() == PARAMETERS * 2 && 0 < capacity <= CONTEXT &&
                old(cache).len() == (LAYERS as int * capacity) * CACHE_RECORD_WORDS),
            match result { Ok(d) => d.valid() && d.position() == 0 && d.limit() == capacity
            && d.model_weights()==bf16_weights(weights@),Err(_)=>true },
    {
        if weights.len() != PARAMETERS * 2 {
            return Err(DecodeError::Weights);
        }
        proof { assert(Weights::BFloat16(weights).values() =~= bf16_weights(weights@)); }
        Self::with_weights(Weights::BFloat16(weights), cache, capacity)
    }
    fn with_weights(
        weights: Weights<'a>,
        cache: &'a mut [u32],
        capacity: usize,
    ) -> (result: Result<Self, DecodeError>)
        ensures result.is_ok() == (weights.count() == PARAMETERS && 0 < capacity <= CONTEXT &&
                old(cache).len() == (LAYERS as int * capacity) * CACHE_RECORD_WORDS),
            match result { Ok(d) => d.valid() && d.position() == 0 && d.limit() == capacity
            && d.model_weights()==weights.values(),Err(_)=>true },
    {
        if weights.len() != PARAMETERS {
            return Err(DecodeError::Weights);
        }
        if capacity == 0 || capacity > CONTEXT {
            return Err(DecodeError::Context);
        }
        let mut cache = match LayeredCache::new(cache, LAYERS, capacity, 2 * K) {
            Ok(c) => c, Err(_) => return Err(DecodeError::Cache),
        };
        cache.finish();
        cache.begin();
        Ok(Self {
            weights,
            cache,
            capacity,
            x: [0.0; HIDDEN],
            norm: [0.0; HIDDEN],
            q: [0.0; Q],
            k: [0.0; K],
            v: [0.0; K],
            attention: [0.0; Q],
            projected: [0.0; HIDDEN],
            gate: [0.0; INTERMEDIATE],
            up: [0.0; INTERMEDIATE],
            scores: [0.0; CONTEXT],
        })
    }
    /// Clears logical state, not guaranteed physical erasure. Caller clears logits.
    pub fn reset(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).position() == 0, final(self).written().len() == 0,
            final(self).model_weights() == old(self).model_weights(), final(self).limit() == old(self).limit(),
    {
        crate::request_isolation::reset_decoder_state(
            &mut self.cache,
            &mut self.x,
            &mut self.norm,
            &mut self.q,
            &mut self.k,
            &mut self.v,
            &mut self.attention,
            &mut self.projected,
            &mut self.gate,
            &mut self.up,
            &mut self.scores,
        );
    }
    /// Maximum number of prompt and generated tokens in one request.
    pub fn capacity(&self) -> (out: usize)
        ensures out == self.limit(),
    {
        self.capacity
    }
    /// Consumes one token and returns next-token logits. Validation errors do not mutate state.
    /// An internal storage error resets the request and logits before returning.
    pub fn step(&mut self, token: usize, logits: &mut [f32]) -> (result: Result<(), DecodeError>)
        requires crate::native_float::native_model(), old(self).valid(),
        ensures final(self).valid(), final(self).model_weights() == old(self).model_weights(),
            final(self).limit() == old(self).limit(), final(logits).len() == old(logits).len(),
            (result is Ok) <==> (token < VOCAB && old(logits).len() == VOCAB && old(self).position() < old(self).limit()),
            match result {
                Ok(()) => final(self).position() == old(self).position() + 1
                    && final(logits)@ == dm::logits(old(self).model_weights(), token as int,
                        canonical_cache(old(self).written()), old(self).position())
                    && canonical_cache(final(self).written()) == dm::layers(old(self).model_weights(), token as int,
                        canonical_cache(old(self).written()), old(self).position(), 28).cache,
                Err(_) => final(self).written() == old(self).written()
                    && final(self).position() == old(self).position() && final(logits)@ == old(logits)@,
            },
    {
        if token >= VOCAB {
            return Err(DecodeError::Token);
        }
        if logits.len() != VOCAB {
            return Err(DecodeError::Output);
        }
        if self.cache.position() >= self.capacity {
            return Err(DecodeError::Context);
        }
        let result = self.step_validated(token, logits);
        if result.is_err() {
            self.reset();
            crate::reset(logits);
        }
        result
    }
    pub closed spec fn layer_ready(&self, layer: int, position: int) -> bool {
        self.weights.count() == PARAMETERS && self.cache.valid() && self.cache.is_active()
        && self.cache.layer_count() == 28 && self.cache.record_words() == 2048
        && self.cache.position_capacity() == self.capacity && 0 < self.capacity <= 2048
        && 0 <= layer <= 28 && 0 <= position < self.capacity
        && self.cache.completed_positions() == if layer < 28 { position } else { position + 1 }
        && self.cache.pending_layer() == if layer < 28 { layer } else { 0int }
        && self.cache.written().len() == (position * 28 + layer) * 2048
    }

    fn run_layer(&mut self, layer: usize, position: usize) -> (result: Result<(), DecodeError>)
        requires nf::native_model(), old(self).layer_ready(layer as int, position as int), layer < 28,
        ensures result is Ok, final(self).layer_ready(layer as int + 1, position as int),
            final(self).model_weights() == old(self).model_weights(), final(self).limit() == old(self).limit(),
            nf::canonical_seq(final(self).x@) == dm::layer(
                old(self).model_weights().subrange(155582464 + layer as int * 15730944, 155582464 + (layer as int + 1) * 15730944),
                nf::canonical_seq(old(self).x@), canonical_cache(old(self).written()), layer as int, position as int).hidden,
            canonical_cache(final(self).written()) == dm::layer(
                old(self).model_weights().subrange(155582464 + layer as int * 15730944, 155582464 + (layer as int + 1) * 15730944),
                nf::canonical_seq(old(self).x@), canonical_cache(old(self).written()), layer as int, position as int).cache,
    {
        assert(Q == 2048 && K == 1024 && EMB == 155582464 && PER_LAYER == 15730944);
        let ghost layer_x = nf::canonical_seq(self.x@);
        let ghost layer_cache = canonical_cache(self.cache.written());
        let ghost layer_w = self.weights.values().subrange(EMB + layer as int * PER_LAYER, EMB + (layer as int + 1) * PER_LAYER);
        let w = self
            .weights
            .slice(EMB + layer * PER_LAYER, EMB + (layer + 1) * PER_LAYER);
        norm(&self.x, w.slice(0, 1024), &mut self.norm);
        matvec(w.slice(1024, 2098176), &self.norm, &mut self.q);
        matvec(w.slice(2098176, 3146752), &self.norm, &mut self.k);
        matvec(w.slice(3146752, 4195328), &self.norm, &mut self.v);
        let output_weights = w.slice(4195328, 6292480);
        head_norm_rope(&mut self.q, w.slice(6292480, 6292608), position);
        head_norm_rope(&mut self.k, w.slice(6292608, 6292736), position);
        let ghost before_cache = self.cache.written();
        assert(before_cache.len() == (position as int * 28 + layer) * 2048);
        match crate::decoder_cache::append_kv(&mut self.cache, layer, &self.k, &self.v) {
            Ok(()) => (), Err(_) => return Err(DecodeError::Cache),
        }
        assert(self.cache.written().len() == before_cache.len() + 2048);
        assert(self.cache.written().len() == (position as int * 28 + layer + 1) * 2048);
        match crate::decoder_attention::run(&self.cache, layer, position, &self.q,
            &mut self.scores, &mut self.attention) {
            Ok(()) => (), Err(_) => return Err(DecodeError::Cache),
        }
        matvec(output_weights, &self.attention, &mut self.projected);
        crate::transformer::add_assign(&mut self.x, &self.projected);
        norm(&self.x, w.slice(6292736, 6293760), &mut self.norm);
        matvec(
            w.slice(6293760, 9439488),
            &self.norm,
            &mut self.gate,
        );
        matvec(
            w.slice(9439488, 12585216),
            &self.norm,
            &mut self.up,
        );
        crate::transformer::silu_mul(&mut self.gate, &self.up);
        matvec(
            w.slice(12585216, 15730944),
            &self.gate,
            &mut self.projected,
        );
        crate::transformer::add_assign(&mut self.x, &self.projected);
        proof {
            assert(nf::canonical_seq(self.x@) == dm::layer(layer_w, layer_x, layer_cache, layer as int, position as int).hidden) by {
                reveal(dm::layer);
            }
            assert(canonical_cache(self.cache.written()) == dm::layer(layer_w, layer_x, layer_cache, layer as int, position as int).cache) by {
                reveal(dm::layer);
            }
        }
        Ok(())
    }

    fn step_validated(&mut self, token: usize, logits: &mut [f32]) -> (result: Result<(), DecodeError>)
        requires crate::native_float::native_model(), old(self).valid(), token < VOCAB,
            old(logits).len() == VOCAB, old(self).position() < old(self).limit(),
        ensures result is Ok, final(self).valid(), final(self).position() == old(self).position() + 1,
            final(self).model_weights() == old(self).model_weights(), final(self).limit() == old(self).limit(),
            final(logits).len() == old(logits).len(),
            final(logits)@ == dm::logits(old(self).model_weights(), token as int,
                canonical_cache(old(self).written()), old(self).position()),
            canonical_cache(final(self).written()) == dm::layers(old(self).model_weights(), token as int,
                canonical_cache(old(self).written()), old(self).position(), 28).cache,
    {
        let ghost weights = self.weights.values();
        let ghost prior = canonical_cache(self.cache.written());
        let position = self.cache.position();
        self.weights.slice(0, EMB).embedding(token, &mut self.x);
        proof {
            dm::layers_start(weights, token as int, prior, position as int);
            assert(nf::canonical_seq(self.x@) == dm::layers(weights, token as int, prior, position as int, 0).hidden);
        }
        let mut layer = 0usize;
        while layer < LAYERS
            invariant nf::native_model(), layer <= 28, token < VOCAB,
                logits.len() == VOCAB, position == old(self).position(),
                self.layer_ready(layer as int, position as int),
                self.model_weights() == old(self).model_weights(), self.limit() == old(self).limit(),
                weights == self.weights.values(), prior == canonical_cache(old(self).written()),
                nf::canonical_seq(self.x@) == dm::layers(weights, token as int, prior, position as int, layer as nat).hidden,
                canonical_cache(self.cache.written()) == dm::layers(weights, token as int, prior, position as int, layer as nat).cache,
            decreases 28 - layer,
        {
            match self.run_layer(layer, position) {
                Ok(()) => (), Err(_) => return Err(DecodeError::Cache),
            }
            proof { dm::layers_next(weights, token as int, prior, position as int, layer as nat); }
            layer += 1;
        }
        norm(
            &self.x,
            self.weights
                .slice(EMB + LAYERS * PER_LAYER, self.weights.len()),
            &mut self.norm,
        );
        matvec(self.weights.slice(0, EMB), &self.norm, logits);
        crate::output::canonicalize(logits);
        proof { reveal(dm::logits); }
        Ok(())
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn primitives_and_rotary_layout() {
        let mut y = [0.0; 2];
        matvec(Weights::Native(&[1.0; 16]), &[2.0; 8], &mut y);
        assert_eq!(y, [16.0; 2]);
        let mut out = [0.0; 8];
        norm(&[2.0; 8], Weights::Native(&[1.0; 8]), &mut out);
        assert!(out.iter().all(|x| (*x - 1.0).abs() < 1e-6));
        let mut head = [1.0; HEAD_DIM];
        head_norm_rope(&mut head, Weights::Native(&[1.0; HEAD_DIM]), 0);
        assert!(head.iter().all(|x| (*x - 1.0).abs() < 1e-6));
        let mut head = [1.0; HEAD_DIM];
        head_norm_rope(&mut head, Weights::Native(&[1.0; HEAD_DIM]), 1);
        assert!((head[0] - (libm::cosf(1.0) - libm::sinf(1.0))).abs() < 1e-6);
        assert!((head[64] - (libm::cosf(1.0) + libm::sinf(1.0))).abs() < 1e-6);
    }
    #[test]
    fn rejects_invalid_weights() {
        assert!(matches!(
            Decoder::new(&[], &mut [], 1),
            Err(DecodeError::Weights)
        ));
        assert!(matches!(
            Decoder::from_bf16_bytes(&[0, 0, 0], &mut [], 1),
            Err(DecodeError::Weights)
        ));
    }
}

impl Drop for Decoder<'_> {
    fn drop(&mut self) {
        self.reset();
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl Decoder<'_> {
    pub proof fn model_weight_count(&self)
        requires self.valid(),
        ensures self.model_weights().len() == PARAMETERS,
    {}
}
}
