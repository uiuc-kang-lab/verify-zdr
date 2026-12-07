//! Hardware arithmetic with an explicit, proof-only native-semantics premise.
//!
//! No runtime NaN normalization is inserted in arithmetic hot loops. Logical
//! values identify all NaN payloads, but distinguish positive and negative zero.
//! `native_model` is a hypothesis, not an axiom or a verified compiler theorem.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::ops::{add_ensures, sub_ensures, mul_ensures, div_ensures};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{lt_ensures, le_ensures, eq_ensures};
#[cfg(verus_keep_ghost)]
use vstd::float::float_cast_spec;

verus! {

pub open spec fn nan(x: f32) -> bool {
    (f32_to_bits(x) & 0x7fff_ffffu32) > 0x7f80_0000u32
}

pub open spec fn canonical(x: f32) -> f32 {
    if nan(x) { spec_literal_decimal::<f32>("NaN") } else { x }
}

pub open spec fn canonical_seq(xs: Seq<f32>) -> Seq<f32> {
    Seq::new(xs.len(), |i: int| canonical(xs[i]))
}

pub proof fn canonical_seq_idempotent(xs: Seq<f32>)
    ensures canonical_seq(canonical_seq(xs)) == canonical_seq(xs),
        forall|i: int| 0 <= i < xs.len() ==> canonical(#[trigger] canonical_seq(xs)[i]) == canonical(xs[i]),
{
    assert forall|i: int| 0 <= i < xs.len() implies canonical(#[trigger] canonical_seq(xs)[i]) == canonical(xs[i]) by {
        canonical_idempotent(xs[i]);
    }
    assert(canonical_seq(canonical_seq(xs)) =~= canonical_seq(xs));
}

pub open spec fn equivalent(x: f32, y: f32) -> bool { canonical(x) == canonical(y) }
pub open spec fn add_value(a: f32, b: f32) -> f32 {
    canonical(canonical(a).ieee_add(canonical(b)))
}
pub open spec fn sub_value(a: f32, b: f32) -> f32 {
    canonical(canonical(a).ieee_sub(canonical(b)))
}
pub open spec fn mul_value(a: f32, b: f32) -> f32 {
    canonical(canonical(a).ieee_mul(canonical(b)))
}
pub open spec fn div_value(a: f32, b: f32) -> f32 {
    canonical(canonical(a).ieee_div(canonical(b)))
}
pub open spec fn neg_value(a: f32) -> f32 {
    if nan(a) { canonical(a) } else { canonical(bits_value(f32_to_bits(a) ^ 0x8000_0000u32)) }
}
pub open spec fn lt_value(a: f32, b: f32) -> bool { canonical(a).ieee_lt(canonical(b)) }
pub open spec fn le_value(a: f32, b: f32) -> bool { canonical(a).ieee_le(canonical(b)) }
pub open spec fn eq_value(a: f32, b: f32) -> bool { canonical(a).ieee_eq(canonical(b)) }
pub open spec fn i32_value(a: f32) -> i32 { canonical(a) as i32 }
pub open spec fn f32_value(a: i32) -> f32 { a as f32 }
pub open spec fn add_result(a: f32, b: f32, o: f32) -> bool { canonical(o) == add_value(a, b) }
pub open spec fn mul_result(a: f32, b: f32, o: f32) -> bool { canonical(o) == mul_value(a, b) }

/// Compiler/hardware bridge, deliberately required rather than asserted.
/// IEEE round-to-nearest-even, gradual underflow, no implicit contraction or
/// fast-math reassociation, and fixed comparison/conversion semantics.
/// The configured process must establish this environment on every execution.
pub open spec fn native_model() -> bool {
    &&& forall|a: f32, b: f32, o: f32| #[trigger] add_ensures(a, b, o)
        ==> canonical(o) == add_value(a, b)
    &&& forall|a: f32, b: f32, o: f32| #[trigger] sub_ensures(a, b, o)
        ==> canonical(o) == sub_value(a, b)
    &&& forall|a: f32, b: f32, o: f32| #[trigger] mul_ensures(a, b, o)
        ==> canonical(o) == mul_value(a, b)
    &&& forall|a: f32, b: f32, o: f32| #[trigger] div_ensures(a, b, o)
        ==> canonical(o) == div_value(a, b)
    &&& forall|a: f32, b: f32, o: bool| #[trigger] lt_ensures(a, b, o)
        ==> o == lt_value(a, b)
    &&& forall|a: f32, b: f32, o: bool| #[trigger] le_ensures(a, b, o)
        ==> o == le_value(a, b)
    &&& forall|a: f32, b: f32, o: bool| #[trigger] eq_ensures(a, b, o)
        ==> o == eq_value(a, b)
    &&& forall|a: f32, o: i32| #[trigger] float_cast_spec(a, o) ==> o == i32_value(a)
    &&& forall|a: i32, o: f32| #[trigger] float_cast_spec(a, o) ==> o == f32_value(a)
}

pub proof fn canonical_idempotent(x: f32)
    ensures canonical(canonical(x)) == canonical(x), nan(canonical(x)) == nan(x),
{
    assert(f32_to_bits(spec_literal_decimal::<f32>("NaN")) == 0x7fc0_0000u32);
    assert((0x7fc0_0000u32 & 0x7fff_ffffu32) > 0x7f80_0000u32) by(bit_vector);
}

/// Useful composition facts; these are proof code only.
pub proof fn canonical_zero()
    ensures canonical(0.0f32) == 0.0f32,
{
    assert((0u32 & 0x7fff_ffffu32) <= 0x7f80_0000u32) by(bit_vector);
}

pub proof fn neg_normalize(a: f32)
    ensures neg_value(a) == neg_value(canonical(a)),
{
    canonical_idempotent(a);
}

pub proof fn add_normalize(a: f32, b: f32)
    ensures add_value(a, b) == add_value(canonical(a), canonical(b)),
{
    canonical_idempotent(a); canonical_idempotent(b);
}
pub proof fn mul_normalize(a: f32, b: f32)
    ensures mul_value(a, b) == mul_value(canonical(a), canonical(b)),
{
    canonical_idempotent(a); canonical_idempotent(b);
}
pub proof fn sub_normalize(a: f32, b: f32)
    ensures sub_value(a, b) == sub_value(canonical(a), canonical(b)),
{
    canonical_idempotent(a); canonical_idempotent(b);
}
pub proof fn div_normalize(a: f32, b: f32)
    ensures div_value(a, b) == div_value(canonical(a), canonical(b)),
{
    canonical_idempotent(a); canonical_idempotent(b);
}

pub proof fn equivalent_transitive(a: f32, b: f32, c: f32)
    requires equivalent(a, b), equivalent(b, c),
    ensures equivalent(a, c),
{}

pub proof fn add_congruent(a: f32, b: f32, c: f32, d: f32, left: f32, right: f32)
    requires equivalent(a, c), equivalent(b, d), add_result(a, b, left), add_result(c, d, right),
    ensures equivalent(left, right),
{}

pub proof fn mul_congruent(a: f32, b: f32, c: f32, d: f32, left: f32, right: f32)
    requires equivalent(a, c), equivalent(b, d), mul_result(a, b, left), mul_result(c, d, right),
    ensures equivalent(left, right),
{}

#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn add(a: f32, b: f32) -> (o: f32)
    requires native_model(), ensures canonical(o) == add_value(a, b),
{ a + b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn sub(a: f32, b: f32) -> (o: f32)
    requires native_model(), ensures canonical(o) == sub_value(a, b),
{ a - b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn mul(a: f32, b: f32) -> (o: f32)
    requires native_model(), ensures canonical(o) == mul_value(a, b),
{ a * b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn div(a: f32, b: f32) -> (o: f32)
    requires native_model(), ensures canonical(o) == div_value(a, b),
{ a / b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn neg(a: f32) -> (o: f32)
    requires native_model(), ensures canonical(o) == neg_value(a),
{
    let bits = a.to_bits() ^ 0x8000_0000u32;
    let o = f32::from_bits(bits);
    let ghost original = f32_to_bits(a);
    assert(((original ^ 0x8000_0000u32) & 0x7fff_ffffu32) == (original & 0x7fff_ffffu32)) by(bit_vector);
    assert(bits_of(o) == bits);
    assert(exists|x: f32| #[trigger] bits_of(x) == bits);
    assert(o == bits_value(bits));
    assert(canonical(o) == neg_value(a));
    o
}
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn lt(a: f32, b: f32) -> (o: bool)
    requires native_model(), ensures o == lt_value(a, b),
{ a < b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn le(a: f32, b: f32) -> (o: bool)
    requires native_model(), ensures o == le_value(a, b),
{ a <= b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn eq(a: f32, b: f32) -> (o: bool)
    requires native_model(), ensures o == eq_value(a, b),
{ a == b }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn to_i32(a: f32) -> (o: i32)
    requires native_model(), ensures o == i32_value(a),
{ a as i32 }
#[cfg_attr(not(feature = "machine-assurance"), inline(always))]
#[cfg_attr(feature = "machine-assurance", inline(never))]
pub fn from_i32(a: i32) -> (o: f32)
    requires native_model(), ensures o == f32_value(a),
{ a as f32 }

pub open spec fn bits_of(x: f32) -> u32 { f32_to_bits(x) }

pub open spec fn bits_value(bits: u32) -> f32 { choose|x: f32| #[trigger] bits_of(x) == bits }

#[inline(always)]
pub fn from_bits(bits: u32) -> (o: f32)
    ensures o == bits_value(bits), f32_to_bits(o) == bits,
{
    let o = f32::from_bits(bits);
    assert(bits_of(o) == bits);
    assert(exists|x: f32| #[trigger] bits_of(x) == bits);
    o
}

pub open spec fn power_bits(n: i32) -> u32 { ((n + 127) as u32) << 23 }

#[inline(always)]
fn power(n: i32) -> (o: f32)
    requires -126 <= n <= 127,
    ensures o == bits_value(power_bits(n)),
{ from_bits(((n + 127) as u32) << 23) }

pub open spec fn coefficients() -> Seq<f32> {
    seq![0.0001984127f32, 0.0013888889f32, 0.008333334f32, 0.041666668f32,
         0.16666667f32, 0.5f32, 1.0f32, 1.0f32]
}

pub open spec fn horner_value(cs: Seq<f32>, x: f32, n: nat) -> f32
    decreases n,
{
    if n == 0 { 0.0f32 }
    else { add_value(mul_value(horner_value(cs, x, (n - 1) as nat), x), cs[n - 1]) }
}

/// Degree-seven polynomial after range reduction. Accuracy is tested, not proved.
#[inline]
pub fn exp_reduced(x: f32) -> (out: f32)
    requires native_model(),
    ensures canonical(out) == horner_value(coefficients(), canonical(x), 8),
{
    let cs = [0.0001984127f32, 0.0013888889f32, 0.008333334f32, 0.041666668f32,
        0.16666667f32, 0.5f32, 1.0f32, 1.0f32];
    assert(cs@ == coefficients());
    let mut out = 0.0f32;
    let mut i = 0usize;
    proof {
        canonical_idempotent(x);
        assert((0u32 & 0x7fff_ffffu32) <= 0x7f80_0000u32) by(bit_vector);
        assert(canonical(0.0f32) == 0.0f32);
    }
    while i < 8
        invariant native_model(), cs@ == coefficients(), i <= 8,
            canonical(canonical(x)) == canonical(x),
            canonical(out) == horner_value(coefficients(), canonical(x), i as nat),
        decreases 8 - i,
    {
        let product = mul(out, x);
        proof { canonical_idempotent(out); canonical_idempotent(product); }
        out = add(product, cs[i]);
        i += 1;
    }
    out
}

pub open spec fn clamp_exponent(n: i32) -> i32 {
    if n < -150 { -150i32 } else if n > 128 { 128i32 } else { n }
}
pub open spec fn exp_exponent(x: f32) -> i32 {
    let half = if (f32_to_bits(x) & 0x8000_0000u32) != 0 { -0.5f32 } else { 0.5f32 };
    clamp_exponent(i32_value(add_value(mul_value(x, 1.4426950408889634f32), half)))
}
pub open spec fn exp_remainder(x: f32, n: i32) -> f32 {
    sub_value(sub_value(x, mul_value(f32_value(n), 0.693145751953125f32)),
        mul_value(f32_value(n), 0.000001428606765330187f32))
}
pub open spec fn scaled_value(y: f32, n: i32) -> f32 {
    if n > 127 {
        mul_value(mul_value(y, bits_value(power_bits(127))), 2.0f32)
    } else if n < -126 {
        mul_value(mul_value(y, bits_value(power_bits((n + 126) as i32))), bits_value(power_bits(-126i32)))
    } else { mul_value(y, bits_value(power_bits(n))) }
}

/// Complete executable exp model, including saturation and NaN handling.
/// This is a dependence model, not an accuracy claim about mathematical exp.
pub open spec fn exp_value(x: f32) -> f32 {
    let x = canonical(x);
    if nan(x) { canonical(bits_value(0x7fc0_0000)) }
    else if lt_value(x, -103.97208404541016f32) { 0.0f32 }
    else if lt_value(88.72283935546875f32, x) { canonical(bits_value(0x7f80_0000)) }
    else {
        let n = exp_exponent(x);
        let r = exp_remainder(x, n);
        scaled_value(horner_value(coefficients(), canonical(r), 8), n)
    }
}

/// Full binary32 range, including subnormals, signed zeros, infinities and NaNs.
/// Uses hardware arithmetic; proof-only canonicalization adds no instructions.
#[inline]
#[cfg(not(feature = "v3-oblivious"))]
pub fn exp(x: f32) -> (out: f32)
    requires native_model(),
    ensures canonical(out) == exp_value(x),
{
    proof {
        canonical_idempotent(x);
        assert((0u32 & 0x7fff_ffffu32) <= 0x7f80_0000u32) by(bit_vector);
        assert(canonical(0.0f32) == 0.0f32);
    }
    let bits = x.to_bits();
    if (bits & 0x7fff_ffffu32) > 0x7f80_0000u32 {
        return from_bits(0x7fc0_0000);
    }
    if lt(x, -103.97208404541016f32) { return 0.0f32; }
    if lt(88.72283935546875f32, x) { return from_bits(0x7f80_0000); }
    let half = if (bits & 0x8000_0000u32) != 0 { -0.5f32 } else { 0.5f32 };
    let scaled = mul(x, 1.4426950408889634f32);
    let rounded = add(scaled, half);
    let raw_n = to_i32(rounded);
    let n = if raw_n < -150 { -150 } else if raw_n > 128 { 128 } else { raw_n };
    let nf = from_i32(n);
    let hi = mul(nf, 0.693145751953125f32);
    let lo = mul(nf, 0.000001428606765330187f32);
    let rhi = sub(x, hi);
    let r = sub(rhi, lo);
    proof {
        canonical_idempotent(scaled); canonical_idempotent(rounded);
        canonical_idempotent(hi); canonical_idempotent(lo); canonical_idempotent(rhi);
        canonical_idempotent(r);
        assert(n == exp_exponent(canonical(x)));
        assert(canonical(r) == exp_remainder(canonical(x), n));
    }
    let y = exp_reduced(r);
    proof { canonical_idempotent(y); }
    if n > 127 {
        let z = mul(y, power(127));
        proof { canonical_idempotent(z); }
        mul(z, 2.0f32)
    } else if n < -126 {
        let z = mul(y, power(n + 126));
        proof { canonical_idempotent(z); }
        mul(z, power(-126))
    } else { mul(y, power(n)) }
}

#[cfg(feature = "v3-oblivious")]
pub fn exp(x: f32) -> (out: f32)
    requires native_model(),
    ensures canonical(out) == exp_value(x),
{ crate::v3_math::exp(x) }

pub proof fn exp_congruent(x: f32, y: f32)
    requires equivalent(x, y),
    ensures exp_value(x) == exp_value(y),
{}

} // verus!
