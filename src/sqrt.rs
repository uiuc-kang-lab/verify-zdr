//! Deterministic binary32 square root using integer significand arithmetic.
//! Used at normalization boundaries, not in matrix multiplication hot loops.
//! The proof establishes dependence and bounds; rounding accuracy is tested.
use vstd::prelude::*;

verus! {
pub open spec fn normalize(m: u32, e: i32, steps: nat) -> (u32, i32)
    decreases steps,
{
    if steps == 0 { (m, e) }
    else if m < 0x0080_0000u32 { normalize((m * 2) as u32, (e - 1) as i32, (steps - 1) as nat) }
    else { normalize(m, e, (steps - 1) as nat) }
}

pub open spec fn search(n: u64, r: u64, bit: u64, steps: nat) -> u64
    decreases steps,
{
    if steps == 0 { r } else {
        let candidate = r | bit;
        let next = if candidate * candidate <= n { candidate } else { r };
        search(n, next, bit >> 1, (steps - 1) as nat)
    }
}

fn integer_root(n: u64) -> (result: u64)
    ensures result == search(n, 0, 0x0080_0000, 24), result < 0x0100_0000,
{
    let mut result = 0u64;
    let mut bit = 0x0080_0000u64;
    let mut i = 0usize;
    while i < 24
        invariant i <= 24, result < 0x0100_0000, bit <= 0x0080_0000,
            search(n, result, bit, (24 - i) as nat) == search(n, 0, 0x0080_0000, 24),
        decreases 24 - i,
    {
        let candidate = result | bit;
        assert(candidate < 0x0100_0000) by(bit_vector)
            requires candidate == result | bit, result < 0x0100_0000u64, bit <= 0x0080_0000u64;
        assert(candidate * candidate < 0x0001_0000_0000_0000) by(nonlinear_arith)
            requires candidate < 0x0100_0000u64;
        #[cfg(feature = "v3-oblivious")]
        { result = crate::embedding::select(candidate * candidate <= n, result as u32, candidate as u32) as u64; }
        #[cfg(not(feature = "v3-oblivious"))]
        if candidate * candidate <= n { result = candidate; }
        assert(bit >> 1 <= 0x0080_0000u64) by(bit_vector) requires bit <= 0x0080_0000u64;
        bit >>= 1;
        i += 1;
    }
    result
}

pub open spec fn positive_bits(bits: u32) -> u32 {
    let raw_exp = (bits >> 23) & 0xffu32;
    let fraction = bits & 0x007f_ffffu32;
    let initial_m = if raw_exp == 0 { fraction } else { fraction | 0x0080_0000u32 };
    let initial_e = if raw_exp == 0 { -126i32 } else { (raw_exp as int - 127) as i32 };
    let normalized = normalize(initial_m, initial_e, 23);
    let m = if normalized.1 % 2 != 0 { (normalized.0 * 2) as u32 } else { normalized.0 };
    let e = if normalized.1 % 2 != 0 { (normalized.1 - 1) as i32 } else { normalized.1 };
    let n = (m as u64) << 23;
    let r = search(n, 0, 0x0080_0000, 24);
    // Use the midpoint square without subtraction; n cannot overflow this type.
    let rounded = if n > r * r + r { (r + 1) as u64 } else { r };
    let exponent = e / 2 + 127;
    if rounded == 0x0100_0000u64 {
        ((exponent + 1) as u32) << 23
    } else {
        ((exponent as u32) << 23) | ((rounded as u32) & 0x007f_ffffu32)
    }
}

pub open spec fn sqrt_bits(bits: u32) -> u32 {
    let magnitude = bits & 0x7fff_ffffu32;
    if magnitude == 0 { bits }
    else if bits >= 0x8000_0000u32 || magnitude > 0x7f80_0000u32 { 0x7fc0_0000u32 }
    else if magnitude == 0x7f80_0000u32 { bits }
    else { positive_bits(bits) }
}

#[cfg(not(feature = "v3-oblivious"))]
fn sqrt_word(bits: u32) -> (result: u32)
    ensures result == sqrt_bits(bits),
{
    let magnitude = bits & 0x7fff_ffffu32;
    if magnitude == 0 { return bits; }
    if bits >= 0x8000_0000u32 || magnitude > 0x7f80_0000u32 {
        return 0x7fc0_0000;
    }
    if magnitude == 0x7f80_0000u32 { return bits; }
    let raw_exp = (bits >> 23) & 0xffu32;
    let fraction = bits & 0x007f_ffffu32;
    assert(raw_exp <= 255 && fraction < 0x0080_0000) by(bit_vector)
        requires raw_exp == (bits >> 23) & 0xffu32, fraction == bits & 0x007f_ffffu32;
    let mut m = if raw_exp == 0 { fraction } else { fraction | 0x0080_0000 };
    assert(m < 0x0100_0000) by(bit_vector)
        requires m == if raw_exp == 0 { fraction } else { fraction | 0x0080_0000u32 },
            fraction < 0x0080_0000u32;
    let mut e = if raw_exp == 0 { -126i32 } else { raw_exp as i32 - 127 };
    let ghost initial_m = m;
    let ghost initial_e = e;
    let mut i = 0usize;
    while i < 23
        invariant i <= 23, m < 0x0100_0000, -126 - i as int <= e <= 128,
            normalize(m, e, (23 - i) as nat) == normalize(initial_m, initial_e, 23),
        decreases 23 - i,
    {
        if m < 0x0080_0000 { m *= 2; e -= 1; }
        i += 1;
    }
    if e % 2 != 0 { m *= 2; e -= 1; }
    let n = (m as u64) << 23;
    let r = integer_root(n);
    assert(r * r + r < 0x0001_0000_0000_0000) by(nonlinear_arith) requires r < 0x0100_0000u64;
    let rounded = if n > r * r + r { r + 1 } else { r };
    let exponent = e / 2 + 127;
    let output = if rounded == 0x0100_0000 {
        ((exponent + 1) as u32) << 23
    } else {
        ((exponent as u32) << 23) | ((rounded as u32) & 0x007f_ffffu32)
    };
    output
}

#[cfg(feature = "v3-oblivious")]
fn sqrt_word(bits: u32) -> (out: u32)
    ensures out == sqrt_bits(bits),
{
    let magnitude = bits & 0x7fff_ffff;
    let invalid = (bits >= 0x8000_0000) | (magnitude > 0x7f80_0000);
    let special = invalid | (magnitude == 0) | (magnitude == 0x7f80_0000);
    // One is a valid fixed dummy input for all exceptional cases.
    let arg = crate::embedding::select(special, bits, 0x3f80_0000);
    let raw = (arg >> 23) & 255;
    let frac = arg & 0x007f_ffff;
    assert(raw <= 255 && frac < 0x0080_0000) by(bit_vector)
        requires raw == (arg >> 23) & 255u32, frac == arg & 0x007f_ffffu32;
    let mut m = crate::embedding::select(raw == 0, frac | 0x0080_0000, frac);
    let mut e = crate::v3_math::select_i32(raw == 0, raw as i32 - 127, -126);
    let ghost initial_m = m;
    let ghost initial_e = e;
    assert(m < 0x0100_0000) by(bit_vector)
        requires frac < 0x0080_0000u32, m == if raw == 0 { frac } else { frac | 0x0080_0000u32 };
    let mut i = 0usize;
    while i < 23
        invariant i <= 23, m < 0x0100_0000, -126 - i as int <= e <= 128,
            normalize(m,e,(23-i) as nat) == normalize(initial_m,initial_e,23),
        decreases 23-i,
    {
        let shift = m < 0x0080_0000;
        m = crate::embedding::select(shift, m, m*2);
        e = crate::v3_math::select_i32(shift, e, e-1);
        i += 1;
    }
    let odd = e % 2 != 0;
    m = crate::embedding::select(odd, m, m*2);
    e = crate::v3_math::select_i32(odd, e, e-1);
    let n = (m as u64) << 23;
    let r = integer_root(n);
    assert(r*r+r < 0x0001_0000_0000_0000) by(nonlinear_arith) requires r < 0x0100_0000u64;
    let rounded = crate::embedding::select(n > r*r+r, r as u32, r as u32 + 1);
    let exponent = e/2 + 127;
    let answer = crate::embedding::select(rounded == 0x0100_0000,
        ((exponent as u32) << 23) | (rounded & 0x007f_ffff), ((exponent+1) as u32) << 23);
    let exception = crate::embedding::select(invalid & (magnitude != 0), bits, 0x7fc0_0000);
    crate::embedding::select(special, answer, exception)
}

pub open spec fn sqrt_value(x: f32) -> f32 {
    crate::native_float::bits_value(sqrt_bits(f32_to_bits(crate::native_float::canonical(x))))
}

pub fn sqrtf(value: f32) -> (result: f32)
    ensures f32_to_bits(result) == sqrt_bits(f32_to_bits(value)), result == sqrt_value(value),
{
    let word = sqrt_word(value.to_bits());
    proof {
        if crate::native_float::nan(value) {
            crate::native_float::canonical_idempotent(value);
            assert(crate::native_float::nan(crate::native_float::canonical(value)));
            assert(sqrt_bits(f32_to_bits(value)) == 0x7fc0_0000u32);
            assert(sqrt_bits(f32_to_bits(crate::native_float::canonical(value))) == 0x7fc0_0000u32);
        }
    }
    assert(word == sqrt_bits(f32_to_bits(crate::native_float::canonical(value))));
    crate::native_float::from_bits(word)
}
}
