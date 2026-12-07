//! Integer-only binary32 division candidate for the V3 x86-64 profile.
//! The result uses round-to-nearest, ties-to-even and a canonical quiet NaN.

const HIDDEN: u32 = 1 << 23;
const INF: u32 = 0x7f80_0000;

#[inline(always)]
fn select(take: bool, yes: u32, no: u32) -> u32 {
    let mask = core::hint::black_box(0u32.wrapping_sub(take as u32));
    no ^ ((no ^ yes) & mask)
}

#[inline(always)]
fn normalize(magnitude: u32) -> (u32, i32) {
    let exponent = magnitude >> 23;
    let fraction = magnitude & (HIDDEN - 1);
    // Zero and nonfinite operands get a safe nonzero significand for
    // the ordinary arithmetic. The final selection supplies their actual result.
    let raw = select((exponent != 0) | (fraction == 0), fraction | HIDDEN, fraction);
    let shift = (raw | 1).leading_zeros() - 8;
    (raw << shift, exponent.max(1) as i32 - shift as i32)
}

#[inline(never)]
#[cfg_attr(not(target_env = "musl"), no_mangle)]
pub extern "C" fn v3_div_bits(a: u32, b: u32) -> u32 {
    let sign = (a ^ b) & 0x8000_0000;
    let x = a & 0x7fff_ffff;
    let y = b & 0x7fff_ffff;
    let (num, ex) = normalize(x);
    let (den, ey) = normalize(y);
    let below = (num < den) as u32;
    let exponent = ex - ey + 127 - below as i32;
    let mut rem = (num << below) - den;
    let mut q = 1;
    // Each iteration appends one quotient bit. The residual stays below den.
    for _ in 0..23 {
        let doubled = rem << 1;
        let take = doubled >= den;
        rem = doubled - select(take, den, 0);
        q = (q << 1) | take as u32;
    }

    let twice = rem << 1;
    let increment = (twice > den) | ((twice == den) & (q & 1 != 0));
    let normal = ((exponent as u32).wrapping_sub(1) << 23)
        .wrapping_add(q + increment as u32);
    let normal = select(exponent >= 255, INF, normal);

    // Round directly in subnormal units. The residual distinguishes exact
    // midpoint from just above it without first rounding the significand.
    let shift = (1 - exponent).clamp(1, 24) as u32;
    let retained = q >> shift;
    let lost = q & ((1 << shift) - 1);
    let half = 1 << (shift - 1);
    let up = (lost > half) | ((lost == half) & ((rem != 0) | (retained & 1 != 0)));
    let tiny = select(exponent < -23, 0, retained + up as u32);
    let finite = select(exponent > 0, normal, tiny);
    let zeros = select((x == 0) | (y == INF), 0, finite);
    let poles = select((y == 0) | (x == INF), INF, zeros);
    let invalid = (x > INF) | (y > INF) | ((x == 0) & (y == 0)) | ((x == INF) & (y == INF));
    select(invalid, 0x7fc0_0000, sign | poles)
}
