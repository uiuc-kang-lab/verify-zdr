#![no_std]
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]
//! Isolated feasibility experiment, not the production decoder arithmetic.
//! The native-semantics bridge is an explicit unproved precondition.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::ops::{add_ensures, mul_ensures};

// Exercise the actual request storage implementation, without copying it.
#[path = "../../src/session.rs"]
pub mod session;
#[cfg(verus_keep_ghost)]
mod bit_contracts;

verus! {

pub open spec fn nan(x: f32) -> bool {
    (f32_to_bits(x) & 0x7fff_ffffu32) > 0x7f80_0000u32
}

/// Signed zeros remain distinct; all NaN signs/payloads share a class.
pub open spec fn equivalent(x: f32, y: f32) -> bool {
    x == y || (nan(x) && nan(y))
}

pub open spec fn add_nan(a: f32, b: f32) -> bool {
    nan(a) || nan(b)
        || (f32_to_bits(a) == 0x7f80_0000u32 && f32_to_bits(b) == 0xff80_0000u32)
        || (f32_to_bits(a) == 0xff80_0000u32 && f32_to_bits(b) == 0x7f80_0000u32)
}

pub open spec fn zero(a: f32) -> bool { a == 0.0f32 || a == -0.0f32 }
pub open spec fn infinite(a: f32) -> bool {
    f32_to_bits(a) == 0x7f80_0000u32 || f32_to_bits(a) == 0xff80_0000u32
}

pub open spec fn mul_nan(a: f32, b: f32) -> bool {
    nan(a) || nan(b) || (zero(a) && infinite(b)) || (infinite(a) && zero(b))
}

pub open spec fn add_result(a: f32, b: f32, o: f32) -> bool {
    if add_nan(a, b) { nan(o) } else { o == a.ieee_add(b) }
}

pub open spec fn mul_result(a: f32, b: f32, o: f32) -> bool {
    if mul_nan(a, b) { nan(o) } else { o == a.ieee_mul(b) }
}

/// NOT asserted as an axiom. Every arithmetic theorem requires this bridge.
/// NaN results have unspecified payloads, while other results use IEEE RNE.
pub open spec fn native_model() -> bool {
    &&& forall|a: f32, b: f32, o: f32|
        #[trigger] add_ensures(a, b, o) ==> add_result(a, b, o)
    &&& forall|a: f32, b: f32, o: f32|
        #[trigger] mul_ensures(a, b, o) ==> mul_result(a, b, o)
}

pub proof fn equivalent_transitive(a: f32, b: f32, c: f32)
    requires equivalent(a, b), equivalent(b, c),
    ensures equivalent(a, c),
{}

pub proof fn add_congruent(a: f32, b: f32, c: f32, d: f32, left: f32, right: f32)
    requires equivalent(a, c), equivalent(b, d),
        add_result(a, b, left), add_result(c, d, right),
    ensures equivalent(left, right),
{}

pub proof fn mul_congruent(a: f32, b: f32, c: f32, d: f32, left: f32, right: f32)
    requires equivalent(a, c), equivalent(b, d),
        mul_result(a, b, left), mul_result(c, d, right),
    ensures equivalent(left, right),
{}

#[inline(always)]
pub fn add(a: f32, b: f32) -> (o: f32)
    requires native_model(),
    ensures add_result(a, b, o),
{ a + b }

#[inline(always)]
pub fn mul(a: f32, b: f32) -> (o: f32)
    requires native_model(),
    ensures mul_result(a, b, o),
{ a * b }

#[derive(Debug, PartialEq, Eq)]
pub enum ShapeError { Length }

pub open spec fn related(xs: Seq<f32>, ys: Seq<f32>) -> bool {
    xs.len() == ys.len() && forall|i: int| 0 <= i < xs.len()
        ==> equivalent(#[trigger] xs[i], ys[i])
}

pub open spec fn dot_trace(w: Seq<f32>, x: Seq<f32>, n: nat, out: f32) -> bool
    decreases n,
{
    if n == 0 { out == 0.0f32 } else {
        exists|previous: f32, product: f32|
            dot_trace(w, x, (n - 1) as nat, previous)
            && mul_result(w[n - 1], x[n - 1], product)
            && add_result(previous, product, out)
    }
}

/// No payload normalization or classification in this loop.
#[inline]
pub fn dot(weights: &[f32], input: &[f32]) -> (out: Result<f32, ShapeError>)
    requires native_model(),
    ensures match out {
        Ok(value) => weights.len() == input.len()
            && dot_trace(weights@, input@, input.len() as nat, value),
        Err(_) => weights.len() != input.len(),
    },
{
    if weights.len() != input.len() { return Err(ShapeError::Length); }
    let mut sum = 0.0f32;
    let mut i = 0usize;
    while i < input.len()
        invariant native_model(), weights.len() == input.len(), i <= input.len(),
            dot_trace(weights@, input@, i as nat, sum),
        decreases input.len() - i,
    {
        let ghost previous = sum;
        let product = mul(weights[i], input[i]);
        sum = add(sum, product);
        proof {
            assert(exists|p: f32, q: f32|
                dot_trace(weights@, input@, i as nat, p)
                && mul_result(weights@[i as int], input@[i as int], q)
                && add_result(p, q, sum));
        }
        i += 1;
    }
    Ok(sum)
}

pub proof fn dot_traces_congruent(w: Seq<f32>, x: Seq<f32>, v: Seq<f32>, y: Seq<f32>,
    n: nat, left: f32, right: f32)
    requires related(w, v), related(x, y), n <= w.len(), n <= x.len(),
        dot_trace(w, x, n, left), dot_trace(v, y, n, right),
    ensures equivalent(left, right),
    decreases n,
{
    if n > 0 {
        let (lp, lq) = choose|p: f32, q: f32|
            dot_trace(w, x, (n - 1) as nat, p)
            && mul_result(w[n - 1], x[n - 1], q) && add_result(p, q, left);
        let (rp, rq) = choose|p: f32, q: f32|
            dot_trace(v, y, (n - 1) as nat, p)
            && mul_result(v[n - 1], y[n - 1], q) && add_result(p, q, right);
        dot_traces_congruent(w, x, v, y, (n - 1) as nat, lp, rp);
        mul_congruent(w[n - 1], x[n - 1], v[n - 1], y[n - 1], lq, rq);
        add_congruent(lp, lq, rp, rq, left, right);
    }
}

/// Exact preservation through the actual Session's initialized view, despite old history.
pub fn cached_roundtrip(cache: &mut session::Session, value: f32) -> (out: f32)
    requires old(cache).valid(), old(cache).contents().len() > 0,
    ensures out == value,
        final(cache).valid(), !final(cache).is_active(), final(cache).initialized() == 0,
        final(cache).contents().len() == old(cache).contents().len(),
        forall|i: int| 0 <= i < final(cache).contents().len()
            ==> #[trigger] final(cache).contents()[i] == 0,
{
    cache.begin();
    let bits = value.to_bits();
    let _result = cache.append(bits);
    assert(_result is Ok);
    let words = cache.initialized_range(0, 1);
    let out = match words {
        Ok(words) => f32::from_bits(words[0]),
        Err(_) => { assert(false); 0.0f32 },
    };
    cache.finish();
    out
}

/// Example authorized observation: reject NaNs without inspecting their payloads.
pub fn observe(value: f32) -> (out: Option<u32>)
    ensures out == if nan(value) { None } else { Some(f32_to_bits(value)) },
{
    let bits = value.to_bits();
    if (bits & 0x7fff_ffffu32) > 0x7f80_0000u32 { None } else { Some(bits) }
}

/// Two real executions with independently initialized caches and arbitrary old contents.
pub fn dot_cached_pair(w: &[f32], x: &[f32], v: &[f32], y: &[f32],
    left_cache: &mut session::Session, right_cache: &mut session::Session)
    -> (out: (Option<u32>, Option<u32>))
    requires native_model(), related(w@, v@), related(x@, y@), w.len() == x.len(),
        old(left_cache).valid(), old(right_cache).valid(),
        old(left_cache).contents().len() > 0, old(right_cache).contents().len() > 0,
    ensures out.0 == out.1,
        final(left_cache).valid(), final(right_cache).valid(),
        !final(left_cache).is_active(), !final(right_cache).is_active(),
        forall|i: int| 0 <= i < final(left_cache).contents().len()
            ==> #[trigger] final(left_cache).contents()[i] == 0,
        forall|i: int| 0 <= i < final(right_cache).contents().len()
            ==> #[trigger] final(right_cache).contents()[i] == 0,
{
    let left = match dot(w, x) { Ok(value) => value, Err(_) => { assert(false); 0.0f32 } };
    let right = match dot(v, y) { Ok(value) => value, Err(_) => { assert(false); 0.0f32 } };
    proof { dot_traces_congruent(w@, x@, v@, y@, x.len() as nat, left, right); }
    let left = cached_roundtrip(left_cache, left);
    let right = cached_roundtrip(right_cache, right);
    (observe(left), observe(right))
}

pub open spec fn coefficients() -> Seq<f32> {
    seq![0.0013888889f32, 0.008333334f32, 0.041666668f32,
        0.16666667f32, 0.5f32, 1.0f32, 1.0f32]
}

pub open spec fn horner_trace(cs: Seq<f32>, x: f32, n: nat, out: f32) -> bool
    decreases n,
{
    if n == 0 { out == 0.0f32 } else {
        exists|previous: f32, product: f32|
            horner_trace(cs, x, (n - 1) as nat, previous)
            && mul_result(previous, x, product)
            && add_result(product, cs[n - 1], out)
    }
}

pub proof fn horner_congruent(cs: Seq<f32>, x: f32, y: f32, n: nat, left: f32, right: f32)
    requires equivalent(x, y), n <= cs.len(),
        horner_trace(cs, x, n, left), horner_trace(cs, y, n, right),
    ensures equivalent(left, right),
    decreases n,
{
    if n > 0 {
        let (lp, lq) = choose|p: f32, q: f32|
            horner_trace(cs, x, (n - 1) as nat, p)
            && mul_result(p, x, q) && add_result(q, cs[n - 1], left);
        let (rp, rq) = choose|p: f32, q: f32|
            horner_trace(cs, y, (n - 1) as nat, p)
            && mul_result(p, y, q) && add_result(q, cs[n - 1], right);
        horner_congruent(cs, x, y, (n - 1) as nat, lp, rp);
        mul_congruent(lp, x, rp, y, lq, rq);
        add_congruent(lq, cs[n - 1], rq, cs[n - 1], left, right);
    }
}

/// Degree-six reduced-domain exp approximation. Numerical accuracy is tested
/// only on [-0.35, 0.35]; this is NOT a full-range exp or production replacement.
/// The dependence/termination proof covers every f32 representation.
pub fn exp_reduced(x: f32) -> (out: f32)
    requires native_model(),
    ensures horner_trace(coefficients(), x, 7, out),
{
    let cs = [0.0013888889f32, 0.008333334f32, 0.041666668f32,
        0.16666667f32, 0.5f32, 1.0f32, 1.0f32];
    assert(cs@ == coefficients());
    let mut out = 0.0f32;
    let mut i = 0usize;
    while i < 7
        invariant native_model(), cs@ == coefficients(), i <= 7,
            horner_trace(coefficients(), x, i as nat, out),
        decreases 7 - i,
    {
        let ghost previous = out;
        let product = mul(out, x);
        out = add(product, cs[i]);
        proof {
            assert(exists|p: f32, q: f32|
                horner_trace(coefficients(), x, i as nat, p)
                && mul_result(p, x, q) && add_result(q, coefficients()[i as int], out));
        }
        i += 1;
    }
    out
}

pub fn exp_observation_pair(x: f32, y: f32) -> (out: (Option<u32>, Option<u32>))
    requires native_model(), equivalent(x, y),
    ensures out.0 == out.1,
{
    let left = exp_reduced(x);
    let right = exp_reduced(y);
    proof { horner_congruent(coefficients(), x, y, 7, left, right); }
    (observe(left), observe(right))
}

}
