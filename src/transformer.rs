//! Verified arithmetic dependence for normalization, rotary embedding, residuals,
//! and gated activation. Numerical accuracy remains separately tested.
use vstd::prelude::*;
use crate::native_float as nf;
use crate::weights::Weights;
#[cfg(verus_keep_ghost)]
use crate::weights::related;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;

verus! {

pub open spec fn squares(x: Seq<f32>, n: nat) -> f32
    decreases n,
{
    if n == 0 { 0.0f32 }
    else { nf::add_value(squares(x, (n - 1) as nat), nf::mul_value(x[n - 1], x[n - 1])) }
}

pub open spec fn norm_scale(x: Seq<f32>) -> f32 {
    let variance = nf::div_value(squares(x, x.len()), nf::f32_value(x.len() as i32));
    nf::div_value(1.0f32, crate::sqrt::sqrt_value(nf::add_value(variance, 0.000001f32)))
}

pub open spec fn norm_value(x: Seq<f32>, w: Seq<f32>, i: int) -> f32 {
    nf::mul_value(nf::mul_value(x[i], norm_scale(x)), w[i])
}

pub open spec fn norm_model(x: Seq<f32>, w: Seq<f32>) -> Seq<f32> {
    Seq::new(x.len(), |i: int| norm_value(x, w, i))
}

pub proof fn squares_congruent(x: Seq<f32>, y: Seq<f32>, n: nat)
    requires related(x, y), n <= x.len(),
    ensures squares(x, n) == squares(y, n),
    decreases n,
{
    if n > 0 { squares_congruent(x, y, (n - 1) as nat); }
}

pub proof fn norm_congruent(x: Seq<f32>, y: Seq<f32>, w: Seq<f32>, v: Seq<f32>, i: int)
    requires related(x, y), related(w, v), 0 <= i < x.len(), i < w.len(),
    ensures norm_value(x, w, i) == norm_value(y, v, i),
{
    squares_congruent(x, y, x.len());
}

pub(crate) fn norm(x: &[f32], w: Weights<'_>, out: &mut [f32])
    requires nf::native_model(), 0 < x.len() <= i32::MAX,
        x.len() == w.count(), old(out).len() == x.len(),
    ensures final(out).len() == old(out).len(),
        nf::canonical_seq(final(out)@) == norm_model(nf::canonical_seq(x@), w.values()),
        forall|i: int| 0 <= i < x.len() ==>
            nf::canonical(#[trigger] final(out)@[i]) == norm_value(x@, w.values(), i),
{
    let mut sum = 0.0f32;
    let mut i = 0usize;
    proof { nf::canonical_zero(); }
    while i < x.len()
        invariant nf::native_model(), i <= x.len(),
            nf::canonical(sum) == squares(x@, i as nat),
        decreases x.len() - i,
    {
        let square = nf::mul(x[i], x[i]);
        sum = nf::add(sum, square);
        i += 1;
    }
    let variance = nf::div(sum, nf::from_i32(x.len() as i32));
    let regularized = nf::add(variance, 0.000001f32);
    let root = crate::sqrt::sqrtf(regularized);
    let scale = nf::div(1.0f32, root);
    proof {
        nf::canonical_idempotent(sum);
        nf::canonical_idempotent(variance);
        nf::canonical_idempotent(regularized);
        assert(nf::canonical(scale) == norm_scale(x@));
    }
    let mut i = 0usize;
    while i < x.len()
        invariant nf::native_model(), 0 < x.len() <= i32::MAX,
            x.len() == w.count(), out.len() == x.len(), out.len() == old(out).len(),
            i <= x.len(), nf::canonical(scale) == norm_scale(x@),
            forall|j: int| 0 <= j < i ==>
                nf::canonical(#[trigger] out@[j]) == norm_value(x@, w.values(), j),
        decreases x.len() - i,
    {
        let scaled = nf::mul(x[i], scale);
        out[i] = nf::mul(scaled, w.get(i));
        i += 1;
    }
    proof {
        nf::canonical_seq_idempotent(x@);
        assert(related(x@, nf::canonical_seq(x@)));
        assert forall|j: int| 0 <= j < x.len() implies
            nf::canonical(#[trigger] out@[j]) == norm_value(nf::canonical_seq(x@), w.values(), j) by {
            norm_congruent(x@, nf::canonical_seq(x@), w.values(), w.values(), j);
        }
        assert(nf::canonical_seq(out@) =~= norm_model(nf::canonical_seq(x@), w.values()));
    }
}

pub open spec fn rotary_value(x: Seq<f32>, position: int, i: int) -> f32 {
    if i < 64 {
        nf::sub_value(nf::mul_value(x[i], crate::rope::cosine(position, i)),
            nf::mul_value(x[i + 64], crate::rope::sine(position, i)))
    } else {
        nf::add_value(nf::mul_value(x[i], crate::rope::cosine(position, i - 64)),
            nf::mul_value(x[i - 64], crate::rope::sine(position, i - 64)))
    }
}

pub open spec fn normalized_head(x: Seq<f32>, w: Seq<f32>) -> Seq<f32> {
    Seq::new(128, |i: int| norm_value(x, w, i))
}

pub open spec fn head_value(x: Seq<f32>, w: Seq<f32>, position: int, i: int) -> f32 {
    rotary_value(normalized_head(x, w), position, i)
}

pub open spec fn head_model(x: Seq<f32>, w: Seq<f32>, position: int) -> Seq<f32> {
    Seq::new(x.len(), |i: int| head_value(x.subrange((i / 128) * 128, (i / 128 + 1) * 128),
        w, position, i % 128))
}

pub proof fn head_congruent(x: Seq<f32>, y: Seq<f32>, w: Seq<f32>, position: int, i: int)
    requires related(x, y), x.len() == 128, w.len() == 128, 0 <= i < 128,
    ensures head_value(x, w, position, i) == head_value(y, w, position, i),
{
    norm_congruent(x, y, w, w, i);
    if i < 64 { norm_congruent(x, y, w, w, i + 64); }
    else { norm_congruent(x, y, w, w, i - 64); }
}

fn rotary_at(normalized: &[f32], position: usize, out: &mut [f32], start: usize)
    requires nf::native_model(), normalized.len() == 128, position < 2048,
        start as int + 128 <= old(out).len(),
    ensures final(out).len() == old(out).len(),
        forall|i: int| 0 <= i < 128 ==>
            nf::canonical(#[trigger] final(out)@[start + i]) == rotary_value(normalized@, position as int, i),
        forall|i: int| 0 <= i < final(out).len() && !(start <= i < start + 128) ==>
            #[trigger] final(out)@[i] == old(out)@[i],
{
    let mut i = 0usize;
    while i < 64
        invariant nf::native_model(), normalized.len() == 128, position < 2048,
            start as int + 128 <= out.len(), out.len() == old(out).len(), i <= 64,
            forall|j: int| 0 <= j < i ==>
                nf::canonical(#[trigger] out@[start + j]) == rotary_value(normalized@, position as int, j),
            forall|j: int| 0 <= j < i ==>
                nf::canonical(#[trigger] out@[start + j + 64]) == rotary_value(normalized@, position as int, j + 64),
            forall|j: int| 0 <= j < out.len() && !(start <= j < start + 128) ==>
                #[trigger] out@[j] == old(out)@[j],
        decreases 64 - i,
    {
        let (s, c) = crate::rope::pair(position, i);
        let left = normalized[i];
        let right = normalized[i + 64];
        out[start + i] = nf::sub(nf::mul(left, c), nf::mul(right, s));
        out[start + i + 64] = nf::add(nf::mul(right, c), nf::mul(left, s));
        i += 1;
    }
    assert forall|j: int| 0 <= j < 128 implies
        nf::canonical(#[trigger] out@[start + j]) == rotary_value(normalized@, position as int, j) by {
        if j >= 64 {
            assert(0 <= j - 64 < 64);
            assert(nf::canonical(out@[start + (j - 64) + 64])
                == rotary_value(normalized@, position as int, (j - 64) + 64));
        }
    }
}

pub(crate) fn head_norm_rope(x: &mut [f32], w: Weights<'_>, position: usize)
    requires nf::native_model(), old(x).len() % 128 == 0,
        old(x).len() <= 2048, w.count() == 128, position < 2048,
    ensures final(x).len() == old(x).len(),
        nf::canonical_seq(final(x)@) == head_model(nf::canonical_seq(old(x)@), w.values(), position as int),
        forall|h: int, i: int| 0 <= h < final(x).len() / 128 && 0 <= i < 128 ==>
            nf::canonical(#[trigger] final(x)@[h * 128 + i])
                == head_value(old(x)@.subrange(h * 128, (h + 1) * 128), w.values(), position as int, i),
{
    let mut start = 0usize;
    while start < x.len()
        invariant nf::native_model(), x.len() == old(x).len(), x.len() <= 2048,
            x.len() % 128 == 0, start <= x.len(), start % 128 == 0,
            w.count() == 128, position < 2048,
            forall|h: int, j: int| 0 <= h < start / 128 && 0 <= j < 128 ==>
                nf::canonical(#[trigger] x@[h * 128 + j])
                    == head_value(old(x)@.subrange(h * 128, (h + 1) * 128), w.values(), position as int, j),
            forall|j: int| start <= j < x.len() ==> #[trigger] x@[j] == old(x)@[j],
        decreases x.len() - start,
    {
        assert(start + 128 <= x.len()) by(nonlinear_arith)
            requires start < x.len(), start % 128 == 0, x.len() % 128 == 0;
        let mut normalized = [0.0f32; 128];
        let ghost before = x@;
        let ghost input = old(x)@.subrange(start as int, start as int + 128);
        norm(&x[start..start + 128], w, &mut normalized);
        assert(before.subrange(start as int, start as int + 128) =~= input);
        rotary_at(&normalized, position, x, start);
        proof {
            assert forall|j: int| 0 <= j < 128 implies
                nf::canonical(#[trigger] x@[start + j]) == head_value(input, w.values(), position as int, j) by {
                if j < 64 {
                    nf::canonical_idempotent(normalized@[j]);
                    nf::canonical_idempotent(normalized@[j + 64]);
                } else {
                    nf::canonical_idempotent(normalized@[j]);
                    nf::canonical_idempotent(normalized@[j - 64]);
                }
            }
            assert((start + 128) % 128 == 0) by(nonlinear_arith) requires start % 128 == 0;
        }
        start += 128;
    }
    proof {
        nf::canonical_seq_idempotent(old(x)@);
        assert forall|j: int| 0 <= j < x.len() implies
            nf::canonical(#[trigger] x@[j]) == head_model(nf::canonical_seq(old(x)@), w.values(), position as int)[j] by {
            lemma_fundamental_div_mod(j, 128);
            lemma_fundamental_div_mod(x.len() as int, 128);
            let h = j / 128;
            let offset = j % 128;
            assert(0 <= h < x.len() / 128) by(nonlinear_arith)
                requires j >= 0, j < x.len(), 0 <= offset < 128,
                    j == h * 128 + offset, x.len() as int == 128 * (x.len() as int / 128);
            let a = old(x)@.subrange(h * 128, (h + 1) * 128);
            let b = nf::canonical_seq(old(x)@).subrange(h * 128, (h + 1) * 128);
            assert(related(a, b));
            head_congruent(a, b, w.values(), position as int, offset);
        }
        assert(nf::canonical_seq(x@) =~= head_model(nf::canonical_seq(old(x)@), w.values(), position as int));
    }
}

pub open spec fn add_model(x: Seq<f32>, y: Seq<f32>) -> Seq<f32> {
    Seq::new(x.len(), |i: int| nf::add_value(x[i], y[i]))
}

pub(crate) fn add_assign(x: &mut [f32], y: &[f32])
    requires nf::native_model(), old(x).len() == y.len(),
    ensures final(x).len() == old(x).len(),
        nf::canonical_seq(final(x)@) == add_model(nf::canonical_seq(old(x)@), nf::canonical_seq(y@)),
        forall|i: int| 0 <= i < final(x).len() ==>
            nf::canonical(#[trigger] final(x)@[i]) == nf::add_value(old(x)@[i], y@[i]),
{
    let mut i = 0usize;
    while i < x.len()
        invariant nf::native_model(), x.len() == old(x).len(), x.len() == y.len(), i <= x.len(),
            forall|j: int| 0 <= j < i ==> nf::canonical(#[trigger] x@[j]) == nf::add_value(old(x)@[j], y@[j]),
            forall|j: int| i <= j < x.len() ==> #[trigger] x@[j] == old(x)@[j],
        decreases x.len() - i,
    {
        x[i] = nf::add(x[i], y[i]);
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < x.len() implies
            nf::canonical(#[trigger] x@[j]) == add_model(nf::canonical_seq(old(x)@), nf::canonical_seq(y@))[j] by {
            nf::add_normalize(old(x)@[j], y@[j]);
        }
        assert(nf::canonical_seq(x@) =~= add_model(nf::canonical_seq(old(x)@), nf::canonical_seq(y@)));
    }
}

pub open spec fn silu_value(g: f32, up: f32) -> f32 {
    nf::mul_value(nf::div_value(g, nf::add_value(1.0f32, nf::exp_value(nf::neg_value(g)))), up)
}

pub open spec fn silu_model(gate: Seq<f32>, up: Seq<f32>) -> Seq<f32> {
    Seq::new(gate.len(), |i: int| silu_value(gate[i], up[i]))
}

pub(crate) fn silu_mul(gate: &mut [f32], up: &[f32])
    requires nf::native_model(), old(gate).len() == up.len(),
    ensures final(gate).len() == old(gate).len(),
        nf::canonical_seq(final(gate)@) == silu_model(nf::canonical_seq(old(gate)@), nf::canonical_seq(up@)),
        forall|i: int| 0 <= i < final(gate).len() ==>
            nf::canonical(#[trigger] final(gate)@[i]) == silu_value(old(gate)@[i], up@[i]),
{
    let mut i = 0usize;
    while i < gate.len()
        invariant nf::native_model(), gate.len() == old(gate).len(), gate.len() == up.len(), i <= gate.len(),
            forall|j: int| 0 <= j < i ==> nf::canonical(#[trigger] gate@[j]) == silu_value(old(gate)@[j], up@[j]),
            forall|j: int| i <= j < gate.len() ==> #[trigger] gate@[j] == old(gate)@[j],
        decreases gate.len() - i,
    {
        let value = gate[i];
        let negative = nf::neg(value);
        let exponential = nf::exp(negative);
        let denominator = nf::add(1.0f32, exponential);
        let activated = nf::div(value, denominator);
        proof {
            nf::canonical_idempotent(negative);
            nf::canonical_idempotent(exponential);
            nf::canonical_idempotent(denominator);
            nf::canonical_idempotent(activated);
        }
        gate[i] = nf::mul(activated, up[i]);
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < gate.len() implies
            nf::canonical(#[trigger] gate@[j]) == silu_model(nf::canonical_seq(old(gate)@), nf::canonical_seq(up@))[j] by {
            nf::neg_normalize(old(gate)@[j]);
            nf::canonical_idempotent(old(gate)@[j]);
            nf::canonical_idempotent(up@[j]);
        }
        assert(nf::canonical_seq(gate@) =~= silu_model(nf::canonical_seq(old(gate)@), nf::canonical_seq(up@)));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;

    fn observation(x: f32) -> u32 {
        if x.is_nan() { 0x7fc0_0000 } else { x.to_bits() }
    }

    #[test]
    fn normalization_overwrites_arbitrary_previous_contents() {
        let mut input = [0.0f32; 1024];
        let mut weights = [0.0f32; 1024];
        for i in 0..1024 {
            input[i] = (i as f32 - 511.0) / 37.0;
            weights[i] = 0.5 + (i % 17) as f32 / 19.0;
        }
        let mut left = [f32::from_bits(0x7fa0_1234); 1024];
        let mut right = [-12345.0f32; 1024];
        norm(&input, Weights::Native(&weights), &mut left);
        norm(&input, Weights::Native(&weights), &mut right);
        let variance = input.iter().map(|v| v * v).sum::<f32>() / 1024.0;
        let scale = 1.0 / (variance + 0.000001).sqrt();
        for i in 0..1024 {
            assert_eq!(observation(left[i]), observation(right[i]));
            let expected = input[i] * scale * weights[i];
            assert_eq!(observation(left[i]), observation(expected));
        }
        input[51] = f32::from_bits(0x7fa0_0123);
        norm(&input, Weights::Native(&weights), &mut left);
        input[51] = f32::from_bits(0xffc0_4321);
        norm(&input, Weights::Native(&weights), &mut right);
        for i in 0..1024 { assert_eq!(observation(left[i]), observation(right[i])); }
    }

    #[test]
    fn normalized_heads_preserve_rotary_pair_layout() {
        let weights = [1.0f32; 128];
        for position in [0, 1, 31, 511, 2047] {
            let mut actual = [0.0f32; 2048];
            for i in 0..2048 { actual[i] = (i as f32 - 1023.0) / 97.0; }
            let mut expected = actual;
            for head in expected.chunks_exact_mut(128) {
                let variance = head.iter().map(|v| v * v).sum::<f32>() / 128.0;
                let scale = 1.0 / (variance + 0.000001).sqrt();
                let mut normalized = [0.0f32; 128];
                for i in 0..128 { normalized[i] = head[i] * scale; }
                for i in 0..64 {
                    let (sine, cosine) = crate::rope::pair(position, i);
                    head[i] = normalized[i] * cosine - normalized[i + 64] * sine;
                    head[i + 64] = normalized[i + 64] * cosine + normalized[i] * sine;
                }
            }
            head_norm_rope(&mut actual, Weights::Native(&weights), position);
            for i in 0..2048 {
                assert_eq!(observation(actual[i]), observation(expected[i]), "position={position}, index={i}");
            }
        }
    }

    #[test]
    fn residual_and_silu_preserve_hardware_behavior_and_nan_classes() {
        let inputs = [-100.0f32, -5.0, -0.0, 0.0, 0.5, 10.0, 100.0, f32::from_bits(0x7fa0_1234)];
        let up = [0.25f32, -2.0, 5.0, -0.0, -1.0, 3.0, 0.5, 1.0];
        let mut residual = inputs;
        add_assign(&mut residual, &up);
        for i in 0..inputs.len() {
            assert_eq!(observation(residual[i]), observation(inputs[i] + up[i]));
        }
        let mut gate = inputs;
        silu_mul(&mut gate, &up);
        for i in 0..inputs.len() {
            let expected = inputs[i] / (1.0 + (-inputs[i]).exp()) * up[i];
            if expected.is_nan() { assert!(gate[i].is_nan()); }
            else {
                assert!(gate[i].to_bits().abs_diff(expected.to_bits()) <= 3,
                    "index={i}, actual={}, expected={expected}", gate[i]);
            }
        }
        let mut other = inputs;
        other[7] = f32::from_bits(0xffc0_9876);
        silu_mul(&mut other, &up);
        for i in 0..inputs.len() { assert_eq!(observation(gate[i]), observation(other[i])); }
    }
}
