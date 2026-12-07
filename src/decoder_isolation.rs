//! Proof-only relational harnesses calling the actual decoder entry points.
//!
//! These theorems cover admitted token steps and raw-logit observations, under
//! `native_model`, identical immutable weights, and the stated public shape.
//! Scratch arrays and prior output-buffer contents are not equality premises.
//! Cache equality identifies NaN payloads internally; the public logits have
//! already passed the verified output canonicalization boundary.
//!
//! This is not a generation/tokenizer/service theorem. Rejected validation
//! buffers, cancellation callbacks, floating-point status flags, timing,
//! addresses, physical erasure, and OS/TEE effects are outside these observations.
//! The entire module is omitted from production builds.
use vstd::prelude::*;
use crate::decoder::{Decoder, DecodeError};
use crate::decoder_cache::canonical_cache;
use crate::native_float::native_model;
use crate::qwen3::VOCAB;

verus! {

/// Two executions of the real public step, with equal current semantic state
/// and unrestricted previous contents of the distinct output/scratch buffers.
pub fn same_current_state_step(left: &mut Decoder, right: &mut Decoder,
    token: usize, left_logits: &mut [f32], right_logits: &mut [f32])
    -> (results: (Result<(), DecodeError>, Result<(), DecodeError>))
    requires native_model(), old(left).valid(), old(right).valid(), token < VOCAB,
        old(left_logits).len() == VOCAB, old(right_logits).len() == VOCAB,
        old(left).model_weights() == old(right).model_weights(),
        old(left).position() == old(right).position(),
        old(left).limit() == old(right).limit(), old(left).position() < old(left).limit(),
        canonical_cache(old(left).written()) == canonical_cache(old(right).written()),
    ensures results.0 is Ok, results.1 is Ok,
        final(left).valid(), final(right).valid(),
        final(left_logits)@ == final(right_logits)@,
        final(left_logits).len() == VOCAB, final(right_logits).len() == VOCAB,
        canonical_cache(final(left).written()) == canonical_cache(final(right).written()),
        final(left).position() == old(left).position() + 1,
        final(right).position() == old(right).position() + 1,
        final(left).model_weights() == old(left).model_weights(),
        final(right).model_weights() == old(right).model_weights(),
        final(left).limit() == old(left).limit(), final(right).limit() == old(right).limit(),
{
    let a = left.step(token, left_logits);
    let b = right.step(token, right_logits);
    (a, b)
}

/// A different complete previous request history in each decoder is forgotten
/// by real reset calls before the same first token is executed.
pub fn reset_then_step(left: &mut Decoder, right: &mut Decoder,
    token: usize, left_logits: &mut [f32], right_logits: &mut [f32])
    -> (results: (Result<(), DecodeError>, Result<(), DecodeError>))
    requires native_model(), old(left).valid(), old(right).valid(), token < VOCAB,
        old(left_logits).len() == VOCAB, old(right_logits).len() == VOCAB,
        old(left).model_weights() == old(right).model_weights(),
        old(left).limit() == old(right).limit(), 0 < old(left).limit(),
    ensures results.0 is Ok, results.1 is Ok,
        final(left).valid(), final(right).valid(),
        final(left_logits)@ == final(right_logits)@,
        canonical_cache(final(left).written()) == canonical_cache(final(right).written()),
        final(left).position() == 1, final(right).position() == 1,
        final(left).model_weights() == old(left).model_weights(),
        final(right).model_weights() == old(right).model_weights(),
        final(left).limit() == old(left).limit(), final(right).limit() == old(right).limit(),
{
    left.reset();
    right.reset();
    assert(left.written() =~= right.written());
    same_current_state_step(left, right, token, left_logits, right_logits)
}

/// Induction over an arbitrary admitted token sequence. The returned ghost
/// traces record every raw-logit vector after an actual step, not just its last
/// value. Entry clearing also defines equal outputs for the empty sequence.
/// The token sequence is supplied identically; this does not prove greedy
/// selection, tokenizer behavior, or an arbitrary cancellation schedule.
pub fn reset_then_replay(left: &mut Decoder, right: &mut Decoder, tokens: &[u32],
    left_logits: &mut [f32], right_logits: &mut [f32])
    -> (observations: Ghost<(Seq<Seq<f32>>, Seq<Seq<f32>>)> )
    requires native_model(), old(left).valid(), old(right).valid(),
        old(left_logits).len() == VOCAB, old(right_logits).len() == VOCAB,
        old(left).model_weights() == old(right).model_weights(),
        old(left).limit() == old(right).limit(), 0 < old(left).limit(),
        tokens.len() <= old(left).limit(),
        forall|i: int| 0 <= i < tokens.len() ==> #[trigger] tokens@[i] < VOCAB,
    ensures final(left).valid(), final(right).valid(),
        observations@.0 == observations@.1, observations@.0.len() == tokens.len(),
        final(left_logits)@ == final(right_logits)@,
        canonical_cache(final(left).written()) == canonical_cache(final(right).written()),
        final(left).position() == tokens.len(), final(right).position() == tokens.len(),
        final(left).model_weights() == old(left).model_weights(),
        final(right).model_weights() == old(right).model_weights(),
        final(left).limit() == old(left).limit(), final(right).limit() == old(right).limit(),
{
    left.reset();
    right.reset();
    crate::reset(left_logits);
    crate::reset(right_logits);
    assert(left.written() =~= right.written());
    assert(left_logits@ =~= right_logits@);
    let ghost mut left_trace: Seq<Seq<f32>> = Seq::empty();
    let ghost mut right_trace: Seq<Seq<f32>> = Seq::empty();
    let mut i = 0usize;
    while i < tokens.len()
        invariant native_model(), i <= tokens.len(),
            tokens.len() <= old(left).limit(),
            forall|j: int| 0 <= j < tokens.len() ==> #[trigger] tokens@[j] < VOCAB,
            left.valid(), right.valid(), left.position() == i, right.position() == i,
            left.model_weights() == old(left).model_weights(),
            right.model_weights() == old(right).model_weights(),
            left.model_weights() == right.model_weights(),
            left.limit() == old(left).limit(), right.limit() == old(right).limit(),
            left.limit() == right.limit(),
            canonical_cache(left.written()) == canonical_cache(right.written()),
            left_logits.len() == VOCAB, right_logits.len() == VOCAB,
            left_logits@ == right_logits@,
            left_trace == right_trace, left_trace.len() == i,
        decreases tokens.len() - i,
    {
        let _results = same_current_state_step(left, right, tokens[i] as usize, left_logits, right_logits);
        proof {
            left_trace = left_trace.push(left_logits@);
            right_trace = right_trace.push(right_logits@);
        }
        i += 1;
    }
    Ghost((left_trace, right_trace))
}

} // verus!
