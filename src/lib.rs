#![no_std]
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]

//! Verified inference and Qwen decoding under an explicit native-float premise.
//! The checked tokenizer/generation/text path composes with the separate TEE
//! boundary and concrete producer; see docs/service-composition.md for premises.
//! Proof annotations and executable code share these files. See PROOF.md for scope.

use vstd::prelude::*;

pub mod kernels;
pub mod native_float;
pub mod output;
pub mod sqrt;
pub mod rope;
mod rope_data;
pub mod embedding;
pub mod session;
pub mod layout;
pub mod cache;
pub mod layered_cache;
pub mod request_isolation;
pub mod qwen3;
#[cfg(feature = "decoder")]
pub mod attention_kernels;
#[cfg(feature = "decoder")]
mod transformer;
#[cfg(feature = "decoder")]
mod decoder_cache;
#[cfg(feature = "decoder")]
pub mod decoder_attention;
#[cfg(feature = "decoder")]
pub mod decoder;
#[cfg(feature = "decoder")]
pub mod decoder_model;
#[cfg(all(feature = "decoder", verus_keep_ghost))]
pub mod decoder_isolation;
#[cfg(feature = "decoder")]
mod weights;
#[cfg(feature = "decoder")]
pub mod generation;
#[cfg(feature = "decoder")]
pub mod generation_verified;
#[cfg(feature = "tokenizer")]
pub mod tokenizer;
#[cfg(all(feature = "tokenizer", feature = "decoder"))]
pub mod text;
#[cfg(feature = "v3-oblivious")]
pub mod v3_prompt;
#[cfg(feature = "v3-oblivious")]
pub mod v3_decode;
#[cfg(feature = "v3-oblivious")]
mod v3_math;
#[cfg(feature = "v3-oblivious")]
pub mod v3_wire;
#[cfg(verus_keep_ghost)]
mod float_bits;

verus! {

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Error {
    DimensionOverflow,
    WeightLength,
    InputLength,
    OutputLength,
    EmptyScores,
    NaNScore,
}

/// Computes a row-major element count without overflowing, including zero axes.
pub fn element_count(rows: usize, cols: usize) -> (result: Result<usize, Error>)
    ensures
        match result {
            Ok(n) => n == rows as int * cols as int,
            Err(e) => e == Error::DimensionOverflow
                && rows as int * cols as int > usize::MAX,
        },
{
    match rows.checked_mul(cols) {
        Some(n) => Ok(n),
        None => Err(Error::DimensionOverflow),
    }
}

/// Logical reset of every designated workspace cell, including unused capacity.
/// This is not a claim about physical erasure of registers or compiler copies.
pub fn reset(workspace: &mut [f32])
    ensures
        final(workspace)@.len() == old(workspace)@.len(),
        forall|i: int| 0 <= i < final(workspace)@.len()
            ==> #[trigger] final(workspace)@[i] == 0.0f32,
        forall|i: int| 0 <= i < final(workspace)@.len()
            ==> f32_to_bits(#[trigger] final(workspace)@[i]) == 0u32,
{
    let mut i = 0usize;
    while i < workspace.len()
        invariant
            i <= workspace@.len(),
            workspace@.len() == old(workspace)@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] workspace@[j] == 0.0f32,
        decreases workspace.len() - i,
    {
        workspace[i] = 0.0f32;
        i += 1;
    }
}

/// The request selected a maximum of a complete allowed arithmetic score trace.
/// Existential trace membership does not assert deterministic floating-point math.
pub open spec fn allowed_prediction(
    weights: Seq<f32>, rows: usize, cols: usize, input: Seq<f32>, best: usize,
) -> bool {
    exists|scores: Seq<f32>|
        kernels::valid_scores(weights, rows, cols, input, scores)
        && kernels::is_first_max(scores, best)
}

/// A complete small linear-model request, with explicit scratch lifecycle.
/// This is a building block, not an autoregressive language model.
/// The caller provides exactly one scratch float per output row.
pub fn linear_predict(
    weights: &[f32], rows: usize, cols: usize, input: &[f32], workspace: &mut [f32],
) -> (result: Result<usize, Error>)
    ensures
        final(workspace)@.len() == old(workspace)@.len(),
        forall|i: int| 0 <= i < final(workspace)@.len()
            ==> #[trigger] final(workspace)@[i] == 0.0f32,
        forall|i: int| 0 <= i < final(workspace)@.len()
            ==> f32_to_bits(#[trigger] final(workspace)@[i]) == 0u32,
        match result {
            Ok(best) => {
                &&& best < rows
                &&& rows == final(workspace)@.len()
                &&& weights@.len() == rows as int * cols as int
                &&& input@.len() == cols
                &&& allowed_prediction(weights@, rows, cols, input@, best)
            },
            Err(_) => true,
        },
{
    reset(workspace);
    if workspace.len() != rows {
        return Err(Error::OutputLength);
    }
    let result = match kernels::matvec(weights, rows, cols, input, workspace) {
        Ok(_) => {
            let ghost scores = workspace@;
            let prediction = kernels::argmax(workspace);
            proof {
                assert(kernels::valid_scores(weights@, rows, cols, input@, scores));
                if let Ok(best) = prediction {
                    assert(kernels::is_first_max(scores, best));
                    assert(allowed_prediction(weights@, rows, cols, input@, best));
                }
            }
            prediction
        },
        Err(e) => Err(e),
    };
    reset(workspace);
    result
}

}
