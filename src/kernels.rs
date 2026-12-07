use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::ops::{add_ensures, mul_ensures};
use crate::{element_count, Error};

verus! {

/// Allowed native-float execution trace. This deliberately does not assume that
/// repeated arithmetic produces identical NaN payloads or proves real arithmetic.
pub open spec fn dot_trace(
    weights: Seq<f32>, input: Seq<f32>, start: int, n: nat, result: f32,
) -> bool
    decreases n,
{
    if n == 0 {
        result == 0.0f32
    } else {
        exists|previous: f32, product: f32|
            dot_trace(weights, input, start, (n - 1) as nat, previous)
            && mul_ensures(weights[start + n - 1], input[n - 1], product)
            && add_ensures(previous, product, result)
    }
}

fn dot(weights: &[f32], input: &[f32], start: usize) -> (result: f32)
    requires start as int + input.len() <= weights.len(),
    ensures dot_trace(weights@, input@, start as int, input.len() as nat, result),
{
    let mut acc = 0.0f32;
    let mut i = 0usize;
    while i < input.len()
        invariant
            start as int + input.len() <= weights.len(),
            i <= input.len(),
            dot_trace(weights@, input@, start as int, i as nat, acc),
        decreases input.len() - i,
    {
        let ghost previous = acc;
        let product = weights[start + i] * input[i];
        acc = acc + product;
        proof {
            assert(exists|p: f32, q: f32|
                dot_trace(weights@, input@, start as int, i as nat, p)
                && mul_ensures(weights@[start as int + i], input@[i as int], q)
                && add_ensures(p, q, acc));
            assert(dot_trace(weights@, input@, start as int, (i + 1) as nat, acc));
        }
        i += 1;
    }
    acc
}

/// Numeric ordering key for a non-NaN IEEE-754 binary32 representation.
/// Both signed zeros deliberately share a key. NaNs are checked separately.
pub open spec fn score_key(bits: u32) -> u32 {
    if bits == 0x8000_0000u32 {
        0x8000_0000u32
    } else if bits >= 0x8000_0000u32 {
        !bits
    } else {
        bits | 0x8000_0000u32
    }
}

pub open spec fn nan_bits(bits: u32) -> bool {
    (bits & 0x7fff_ffffu32) > 0x7f80_0000u32
}

/// Selection specification over representations, including first-index ties.
pub open spec fn is_first_max(scores: Seq<f32>, best: usize) -> bool {
    &&& best < scores.len()
    &&& forall|i: int| 0 <= i < scores.len()
        ==> !nan_bits(scores[i].to_bits_spec())
    &&& forall|i: int| 0 <= i < scores.len()
        ==> score_key(scores[i].to_bits_spec())
            <= score_key(scores[best as int].to_bits_spec())
    &&& forall|i: int| 0 <= i < best
        ==> score_key(scores[i].to_bits_spec())
            < score_key(scores[best as int].to_bits_spec())
}

/// A complete score vector produced by the specified row-major arithmetic traces.
pub open spec fn valid_scores(
    weights: Seq<f32>, rows: usize, cols: usize, input: Seq<f32>, scores: Seq<f32>,
) -> bool {
    &&& scores.len() == rows
    &&& weights.len() == rows as int * cols as int
    &&& input.len() == cols
    &&& forall|i: int| 0 <= i < rows
        ==> dot_trace(weights, input, i * cols, cols as nat, scores[i])
}

/// Public shape validation, independent of output values and arithmetic results.
pub open spec fn valid_shape(
    weight_len: nat, rows: usize, cols: usize, input_len: nat, output_len: nat,
) -> bool {
    &&& rows as int * cols as int <= usize::MAX
    &&& weight_len == rows as int * cols as int
    &&& input_len == cols
    &&& rows <= output_len
}

pub fn key(bits: u32) -> (result: u32)
    ensures result == score_key(bits),
{
    if bits == 0x8000_0000u32 {
        0x8000_0000u32
    } else if bits >= 0x8000_0000u32 {
        !bits
    } else {
        bits | 0x8000_0000u32
    }
}

/// First maximum by binary32 ordering; rejects empty input and any NaN.
/// Infinities are allowed and -0.0 ties with +0.0.
pub fn argmax(scores: &[f32]) -> (result: Result<usize, Error>)
    ensures
        match result {
            Ok(best) => is_first_max(scores@, best),
            Err(e) => (e == Error::EmptyScores && scores@.len() == 0)
                || (e == Error::NaNScore && exists|i: int| 0 <= i < scores@.len()
                    && nan_bits(scores@[i].to_bits_spec())),
        },
{
    if scores.len() == 0 {
        return Err(Error::EmptyScores);
    }
    let first = scores[0].to_bits();
    if (first & 0x7fff_ffffu32) > 0x7f80_0000u32 {
        return Err(Error::NaNScore);
    }
    let mut best = 0usize;
    let mut best_key = key(first);
    let mut i = 1usize;
    while i < scores.len()
        invariant
            1 <= i <= scores@.len(),
            best < i,
            best_key == score_key(scores@[best as int].to_bits_spec()),
            forall|j: int| 0 <= j < i ==> !nan_bits(scores@[j].to_bits_spec()),
            forall|j: int| 0 <= j < i
                ==> score_key(scores@[j].to_bits_spec()) <= best_key,
            forall|j: int| 0 <= j < best
                ==> score_key(scores@[j].to_bits_spec()) < best_key,
        decreases scores.len() - i,
    {
        let bits = scores[i].to_bits();
        if (bits & 0x7fff_ffffu32) > 0x7f80_0000u32 {
            return Err(Error::NaNScore);
        }
        let current = key(bits);
        if current > best_key {
            best = i;
            best_key = current;
        }
        i += 1;
    }
    Ok(best)
}

/// Scalar row-major matrix-vector multiplication. Shape errors are atomic:
/// no output is changed. On success all rows are overwritten; the tail is kept.
pub fn matvec(
    weights: &[f32], rows: usize, cols: usize, input: &[f32], output: &mut [f32],
) -> (result: Result<usize, Error>)
    ensures
        final(output)@.len() == old(output)@.len(),
        (result is Ok) <==> valid_shape(
            weights@.len(), rows, cols, input@.len(), old(output)@.len()),
        match result {
            Ok(n) => {
                &&& n == rows
                &&& weights@.len() == rows as int * cols as int
                &&& input@.len() == cols
                &&& rows <= final(output)@.len()
                &&& forall|i: int| 0 <= i < rows
                    ==> dot_trace(weights@, input@, i * cols, cols as nat,
                        final(output)@[i])
                &&& forall|i: int| rows <= i < final(output)@.len()
                    ==> #[trigger] final(output)@[i] == old(output)@[i]
            },
            Err(e) => {
                &&& final(output)@ == old(output)@
                &&& match e {
                    Error::DimensionOverflow => rows as int * cols as int > usize::MAX,
                    Error::WeightLength => {
                        &&& rows as int * cols as int <= usize::MAX
                        &&& weights@.len() != rows as int * cols as int
                    },
                    Error::InputLength => {
                        &&& rows as int * cols as int <= usize::MAX
                        &&& weights@.len() == rows as int * cols as int
                        &&& input@.len() != cols
                    },
                    Error::OutputLength => {
                        &&& rows as int * cols as int <= usize::MAX
                        &&& weights@.len() == rows as int * cols as int
                        &&& input@.len() == cols
                        &&& old(output)@.len() < rows
                    },
                    _ => false,
                }
            },
        },
{
    let n = match element_count(rows, cols) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if weights.len() != n { return Err(Error::WeightLength); }
    if input.len() != cols { return Err(Error::InputLength); }
    if output.len() < rows { return Err(Error::OutputLength); }

    let mut row = 0usize;
    while row < rows
        invariant
            row <= rows,
            weights@.len() == rows as int * cols as int,
            weights@.len() <= usize::MAX,
            input@.len() == cols,
            rows <= output@.len(),
            output@.len() == old(output)@.len(),
            forall|i: int| 0 <= i < row
                ==> dot_trace(weights@, input@, i * cols, cols as nat, output@[i]),
            forall|i: int| row <= i < output@.len()
                ==> #[trigger] output@[i] == old(output)@[i],
        decreases rows - row,
    {
        assert(row as int * cols + cols <= rows as int * cols) by(nonlinear_arith)
            requires row < rows, 0 <= cols;
        assert(0 <= row as int * cols <= rows as int * cols) by(nonlinear_arith)
            requires 0 <= row <= rows, 0 <= cols;
        let base = row * cols;
        let acc = dot(weights, input, base);
        output[row] = acc;
        row += 1;
    }
    Ok(rows)
}

}
