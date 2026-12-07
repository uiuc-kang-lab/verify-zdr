//! Qwen3-0.6B dimensions and bounded cache layout; not a decoder implementation.
use vstd::prelude::*;

verus! {
pub const LAYERS: usize = 28;
pub const HIDDEN: usize = 1024;
pub const INTERMEDIATE: usize = 3072;
pub const QUERY_HEADS: usize = 16;
pub const KV_HEADS: usize = 8;
// Explicit checkpoint dimension: HIDDEN / QUERY_HEADS would be incorrect.
pub const HEAD_DIM: usize = 128;
pub const VOCAB: usize = 151936;
pub const CONTEXT: usize = 2048;
// Each cache (K or V) is [layer, token, kv_head, channel].
pub const CACHE_ELEMENTS: usize = 58720256;
pub const KV_BYTES_F32: usize = 469762048;
// Actual decoder storage is [token, layer, K then V], preserving FP32 bits.
pub const CACHE_RECORD_WORDS: usize = 2048;
pub const CACHE_WORDS: usize = 117440512;
pub const PARAMETERS: usize = 596049920;
pub const WEIGHT_BYTES_F32: usize = 2384199680;

/// Plan the actual decoder KV and generated-ID regions in one u32 allocation.
/// Excludes model weights, logits, decoder stack and tokenizer/text buffers.
pub fn workspace_plan(capacity: usize, output_words: usize, byte_budget: usize)
    -> (result: Option<crate::layout::Layout>)
    ensures
        (result is Some) <==> (0 < capacity <= 2048 && output_words <= 2048
            && (capacity as int * 57344 + output_words) * 4 <= byte_budget),
        match result {
            Some(p) => p.cache_words == capacity as int * 57344
                && p.output_start == p.cache_words
                && p.scratch_start == p.total_words
                && p.total_words == p.cache_words as int + output_words
                && p.total_bytes == p.total_words as int * 4
                && p.total_bytes <= byte_budget,
            None => true,
        },
{
    if capacity == 0 || capacity > CONTEXT || output_words > CONTEXT {
        return None;
    }
    crate::layout::plan(capacity, LAYERS * CACHE_RECORD_WORDS, output_words, 0, byte_budget)
}

/// Validates every coordinate before calculating a K or V cache offset.
/// Returns None for all invalid coordinates; there are no caller preconditions.
pub fn cache_index(layer: usize, token: usize, head: usize, channel: usize)
    -> (result: Option<usize>)
    ensures
        (result is Some) <==> (layer < 28 && token < 2048 && head < 8 && channel < 128),
        match result {
            Some(index) => index < 58720256
                && index == ((layer as int * 2048 + token) * 8 + head) * 128 + channel,
            None => true,
        },
{
    if layer >= LAYERS || token >= CONTEXT || head >= KV_HEADS || channel >= HEAD_DIM {
        return None;
    }
    Some(((layer * CONTEXT + token) * KV_HEADS + head) * HEAD_DIM + channel)
}
}
