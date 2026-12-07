//! Verified attention arithmetic over initialized current-request cache records.
//! Arithmetic dependence is conditional on the native floating-point model.
use vstd::prelude::*;
use crate::native_float::{add, sub, mul, div, exp, lt, from_bits};
#[cfg(verus_keep_ghost)]
use crate::native_float::{native_model, canonical, canonical_idempotent,
    canonical_zero, bits_value, add_value, sub_value, mul_value, div_value,
    exp_value, lt_value};

verus! {

pub open spec fn dot_keys_value(q: Seq<f32>, keys: Seq<u32>, n: nat) -> f32
    decreases n,
{
    if n == 0 { 0.0f32 } else {
        add_value(dot_keys_value(q, keys, (n - 1) as nat),
            mul_value(q[n - 1], bits_value(keys[n - 1])))
    }
}

#[inline]
pub fn dot_keys(q: &[f32], keys: &[u32]) -> (out: f32)
    requires native_model(), q.len() == keys.len(),
    ensures canonical(out) == dot_keys_value(q@, keys@, q.len() as nat),
{
    proof { canonical_zero(); }
    let mut sum = 0.0f32;
    let mut i = 0usize;
    while i < q.len()
        invariant native_model(), q.len() == keys.len(), i <= q.len(),
            canonical(sum) == dot_keys_value(q@, keys@, i as nat),
        decreases q.len() - i,
    {
        let key = from_bits(keys[i]);
        let product = mul(q[i], key);
        proof { canonical_idempotent(sum); canonical_idempotent(product); }
        sum = add(sum, product);
        i += 1;
    }
    sum
}

pub open spec fn accumulated_value(old: f32, value: u32, probability: f32) -> f32 {
    add_value(old, mul_value(probability, bits_value(value)))
}

#[inline]
pub fn accumulate(out: &mut [f32], values: &[u32], probability: f32)
    requires native_model(), old(out).len() == values.len(),
    ensures final(out).len() == old(out).len(),
        forall|i: int| 0 <= i < final(out).len() ==>
            canonical(#[trigger] final(out)@[i])
                == accumulated_value(old(out)@[i], values@[i], probability),
{
    let mut i = 0usize;
    while i < out.len()
        invariant native_model(), out.len() == old(out).len(), out.len() == values.len(),
            i <= out.len(),
            forall|j: int| 0 <= j < i ==> canonical(#[trigger] out@[j])
                == accumulated_value(old(out)@[j], values@[j], probability),
            forall|j: int| i <= j < out.len() ==> #[trigger] out@[j] == old(out)@[j],
        decreases out.len() - i,
    {
        let value = from_bits(values[i]);
        let product = mul(probability, value);
        proof { canonical_idempotent(product); }
        out[i] = add(out[i], product);
        i += 1;
    }
}

/// Ignore NaNs, and choose the first value for equal comparisons (including
/// differently signed zeros). The initial candidate is negative infinity.
pub open spec fn maximum(scores: Seq<f32>, n: nat) -> f32
    decreases n,
{
    if n == 0 { bits_value(0xff80_0000u32) } else {
        let previous = maximum(scores, (n - 1) as nat);
        if lt_value(previous, scores[n - 1]) { canonical(scores[n - 1]) }
        else { previous }
    }
}

pub open spec fn numerator(scores: Seq<f32>, i: int) -> f32 {
    exp_value(sub_value(scores[i], maximum(scores, scores.len())))
}

pub open spec fn denominator(scores: Seq<f32>, n: nat) -> f32
    decreases n,
{
    if n == 0 { 0.0f32 } else {
        add_value(denominator(scores, (n - 1) as nat), numerator(scores, n - 1))
    }
}

pub open spec fn softmax_value(scores: Seq<f32>, i: int) -> f32 {
    div_value(numerator(scores, i), denominator(scores, scores.len()))
}

pub open spec fn related_floats(left: Seq<f32>, right: Seq<f32>) -> bool {
    left.len() == right.len() && forall|i: int| 0 <= i < left.len() ==>
        canonical(#[trigger] left[i]) == canonical(right[i])
}

pub open spec fn related_words(left: Seq<u32>, right: Seq<u32>) -> bool {
    left.len() == right.len() && forall|i: int| 0 <= i < left.len() ==>
        canonical(bits_value(#[trigger] left[i])) == canonical(bits_value(right[i]))
}

pub proof fn dot_keys_congruent(q: Seq<f32>, keys: Seq<u32>, r: Seq<f32>, other: Seq<u32>, n: nat)
    requires related_floats(q, r), related_words(keys, other), n <= q.len(), n <= keys.len(),
    ensures dot_keys_value(q, keys, n) == dot_keys_value(r, other, n),
    decreases n,
{
    if n > 0 { dot_keys_congruent(q, keys, r, other, (n - 1) as nat); }
}

pub proof fn accumulated_congruent(a: f32, b: f32, left: u32, right: u32, p: f32, q: f32)
    requires canonical(a) == canonical(b), canonical(p) == canonical(q),
        canonical(bits_value(left)) == canonical(bits_value(right)),
    ensures accumulated_value(a, left, p) == accumulated_value(b, right, q),
{}

pub proof fn maximum_congruent(left: Seq<f32>, right: Seq<f32>, n: nat)
    requires related_floats(left, right), n <= left.len(),
    ensures maximum(left, n) == maximum(right, n),
    decreases n,
{
    if n > 0 { maximum_congruent(left, right, (n - 1) as nat); }
}

pub proof fn numerator_congruent(left: Seq<f32>, right: Seq<f32>, i: int)
    requires related_floats(left, right), 0 <= i < left.len(),
    ensures numerator(left, i) == numerator(right, i),
{
    maximum_congruent(left, right, left.len());
}

pub proof fn denominator_congruent(left: Seq<f32>, right: Seq<f32>, n: nat)
    requires related_floats(left, right), n <= left.len(),
    ensures denominator(left, n) == denominator(right, n),
    decreases n,
{
    if n > 0 {
        denominator_congruent(left, right, (n - 1) as nat);
        numerator_congruent(left, right, n - 1);
    }
}

pub proof fn softmax_congruent(left: Seq<f32>, right: Seq<f32>, i: int)
    requires related_floats(left, right), 0 <= i < left.len(),
    ensures softmax_value(left, i) == softmax_value(right, i),
{
    numerator_congruent(left, right, i);
    denominator_congruent(left, right, left.len());
}

/// Fully overwrites scores with normalized weights. This specifies the actual
/// approximation and reduction order, not mathematical softmax accuracy.
#[inline]
pub fn softmax(scores: &mut [f32])
    requires native_model(), old(scores).len() > 0,
    ensures final(scores).len() == old(scores).len(),
        forall|i: int| 0 <= i < final(scores).len() ==>
            canonical(#[trigger] final(scores)@[i]) == softmax_value(old(scores)@, i),
{
    let ghost original = scores@;
    let mut max = from_bits(0xff80_0000u32);
    proof {
        canonical_zero();
        assert((0xff80_0000u32 & 0x7fff_ffffu32) <= 0x7f80_0000u32) by(bit_vector);
        assert(canonical(max) == max);
    }
    let mut i = 0usize;
    while i < scores.len()
        invariant native_model(), scores@ == original, scores.len() == old(scores).len(),
            i <= scores.len(), canonical(max) == maximum(original, i as nat),
        decreases scores.len() - i,
    {
        proof { canonical_idempotent(max); }
        #[cfg(feature = "v3-oblivious")]
        { max = crate::v3_math::select_float(lt(max, scores[i]), max, scores[i]); }
        #[cfg(not(feature = "v3-oblivious"))]
        if lt(max, scores[i]) { max = scores[i]; }
        i += 1;
    }
    let mut sum = 0.0f32;
    let mut i = 0usize;
    while i < scores.len()
        invariant native_model(), scores.len() == original.len(), original == old(scores)@,
            i <= scores.len(), canonical(max) == maximum(original, original.len()),
            canonical(sum) == denominator(original, i as nat),
            forall|j: int| 0 <= j < i ==> canonical(#[trigger] scores@[j]) == numerator(original, j),
            forall|j: int| i <= j < scores.len() ==> #[trigger] scores@[j] == original[j],
        decreases scores.len() - i,
    {
        let difference = sub(scores[i], max);
        proof { canonical_idempotent(difference); canonical_idempotent(max); }
        let value = exp(difference);
        proof { canonical_idempotent(value); canonical_idempotent(sum); }
        scores[i] = value;
        sum = add(sum, value);
        i += 1;
    }
    let mut i = 0usize;
    while i < scores.len()
        invariant native_model(), scores.len() == original.len(), original == old(scores)@,
            i <= scores.len(), canonical(sum) == denominator(original, original.len()),
            forall|j: int| 0 <= j < i ==> canonical(#[trigger] scores@[j]) == softmax_value(original, j),
            forall|j: int| i <= j < scores.len() ==> canonical(#[trigger] scores@[j]) == numerator(original, j),
        decreases scores.len() - i,
    {
        proof { canonical_idempotent(scores@[i as int]); canonical_idempotent(sum); }
        scores[i] = div(scores[i], sum);
        i += 1;
    }
}

} // verus!
