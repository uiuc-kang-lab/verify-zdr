//! V3 arithmetic selection using the existing full-width mask primitive.
use crate::{embedding::select, native_float as nf};
use vstd::prelude::*;

verus! {
#[inline(always)]
pub(crate) fn select_float(take: bool, previous: f32, value: f32) -> (out: f32)
    ensures out == if take { value } else { previous },
{
    let bits = select(take, previous.to_bits(), value.to_bits());
    nf::from_bits(bits)
}

#[inline(always)]
pub(crate) fn select_i32(take: bool, previous: i32, value: i32) -> (out: i32)
    ensures out == if take { value } else { previous },
{
    let a = previous as u32;
    let b = value as u32;
    let bits = select(take, a, b);
    let out = bits as i32;
    assert(out == if take { value } else { previous }) by(bit_vector)
        requires a == previous as u32, b == value as u32,
            bits == if take { b } else { a }, out == bits as i32;
    out
}

/// Perform the reference polynomial and scaling for every input, including
/// NaNs and saturation cases. Use zero as the safe dummy polynomial input.
pub(crate) fn exp(x: f32) -> (out: f32)
    requires nf::native_model(),
    ensures nf::canonical(out) == nf::exp_value(x),
{
    let bits = x.to_bits();
    let nan = (bits & 0x7fff_ffffu32) > 0x7f80_0000u32;
    let low = nf::lt(x, -103.97208404541016f32);
    let high = nf::lt(88.72283935546875f32, x);
    let arg = select_float(nan | low | high, x, 0.0f32);
    let half = select_float((arg.to_bits() & 0x8000_0000u32) != 0, 0.5f32, -0.5f32);
    let scaled = nf::mul(arg, 1.4426950408889634f32);
    let rounded = nf::add(scaled, half);
    let raw = nf::to_i32(rounded);
    let n = select_i32(raw > 128, select_i32(raw < -150, raw, -150), 128);
    let nf32 = nf::from_i32(n);
    let hi = nf::mul(nf32, 0.693145751953125f32);
    let lo = nf::mul(nf32, 0.000001428606765330187f32);
    let rhi = nf::sub(arg, hi);
    let r = nf::sub(rhi, lo);
    let y = nf::exp_reduced(r);
    let first = select_i32(n > 127, select_i32(n < -126, n, n + 126), 127);
    let p = nf::from_bits(((first + 127) as u32) << 23);
    let z = nf::mul(y, p);
    let factor = select_float(n < -126, 2.0f32, nf::from_bits(0x0080_0000));
    let twice = nf::mul(z, factor);
    let normal = select_float((n < -126) | (n > 127), z, twice);
    let upper = select_float(high, normal, nf::from_bits(0x7f80_0000));
    let lower = select_float(low, upper, 0.0f32);
    let out = select_float(nan, lower, nf::from_bits(0x7fc0_0000));
    proof {
        nf::canonical_idempotent(x);
        if nan || low || high {
            assert((0u32 & 0x7fff_ffffu32) <= 0x7f80_0000u32) by(bit_vector);
        } else {
            nf::canonical_idempotent(scaled); nf::canonical_idempotent(rounded);
            nf::canonical_idempotent(hi); nf::canonical_idempotent(lo); nf::canonical_idempotent(rhi);
            nf::canonical_idempotent(r); nf::canonical_idempotent(y); nf::canonical_idempotent(z);
            assert(n == nf::exp_exponent(nf::canonical(x)));
            assert(nf::canonical(r) == nf::exp_remainder(nf::canonical(x), n));
            if n > 127 {
                assert(first == 127);
            } else if n < -126 {
                assert(first == n + 126);
                assert(nf::power_bits(-126i32) == 0x0080_0000) by(compute);
            } else {
                assert(first == n);
            }
        }
    }
    out
}
}
