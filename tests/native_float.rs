//! Numerical checks supplement the dependence proof; they do not prove the
//! compiler/hardware premise or a mathematical error bound for exp.
use confined_inference::native_float as native;
use std::hint::black_box;

const EDGE_BITS: &[u32] = &[
    0, 0x8000_0000, 1, 0x8000_0001, 0x007f_ffff, 0x807f_ffff,
    0x0080_0000, 0x8080_0000, 0x3f7f_ffff, 0x3f80_0000, 0x3f80_0001,
    0xbf7f_ffff, 0xbf80_0000, 0xbf80_0001, 0x7f7f_ffff, 0xff7f_ffff,
    0x7f80_0000, 0xff80_0000, 0x7fc0_0000, 0x7fc0_0001, 0x7fff_ffff,
    0xffc0_0000, 0xffc0_0001, 0xffff_ffff, 0x7f80_0001, 0x7fa0_1234,
    0x7fbf_ffff, 0xff80_0001, 0xffa0_1234, 0xffbf_ffff,
];

fn observation(x: f32) -> u32 {
    if x.is_nan() { 0x7fc0_0000 } else { x.to_bits() }
}

fn another_nan(x: f32) -> f32 {
    if x.is_nan() { f32::from_bits((x.to_bits() ^ 0x8040_0000) | 1) } else { x }
}

#[test]
fn primitive_wrappers_match_hardware_and_ignore_nan_payloads() {
    for &a in EDGE_BITS {
        let x = black_box(f32::from_bits(a));
        let other = black_box(another_nan(x));
        assert_eq!(native::neg(x).to_bits(), (-x).to_bits());
        assert_eq!(observation(native::neg(x)), observation(native::neg(other)));
        assert_eq!(native::to_i32(x), x as i32);
        assert_eq!(native::to_i32(x), native::to_i32(other));
        assert_eq!(native::from_bits(a).to_bits(), a);
        for &b in EDGE_BITS {
            let y = black_box(f32::from_bits(b));
            let other_y = black_box(another_nan(y));
            for (got, expected, paired) in [
                (native::add(x, y), x + y, native::add(other, other_y)),
                (native::sub(x, y), x - y, native::sub(other, other_y)),
                (native::mul(x, y), x * y, native::mul(other, other_y)),
                (native::div(x, y), x / y, native::div(other, other_y)),
            ] {
                assert_eq!(observation(got), observation(expected));
                assert_eq!(observation(got), observation(paired));
            }
            assert_eq!(native::lt(x, y), x < y);
            assert_eq!(native::lt(x, y), native::lt(other, other_y));
            assert_eq!(native::le(x, y), x <= y);
            assert_eq!(native::le(x, y), native::le(other, other_y));
            assert_eq!(native::eq(x, y), x == y);
            assert_eq!(native::eq(x, y), native::eq(other, other_y));
        }
    }
    for n in [i32::MIN, -16_777_217, -151, -1, 0, 1, 128, 16_777_217, i32::MAX] {
        assert_eq!(native::from_i32(black_box(n)).to_bits(), (n as f32).to_bits());
    }
}

#[test]
fn exp_handles_signed_zero_infinities_nans_and_subnormals() {
    assert_eq!(native::exp(0.0).to_bits(), 1.0f32.to_bits());
    assert_eq!(native::exp(-0.0).to_bits(), 1.0f32.to_bits());
    assert_eq!(native::exp(f32::INFINITY), f32::INFINITY);
    assert_eq!(native::exp(f32::NEG_INFINITY).to_bits(), 0);
    assert_eq!(native::exp(-104.0).to_bits(), 0);
    assert_eq!(native::exp(89.0), f32::INFINITY);
    for &bits in EDGE_BITS {
        let x = f32::from_bits(bits);
        if x.is_nan() {
            assert_eq!(native::exp(black_box(x)).to_bits(), 0x7fc0_0000);
        }
    }
    for x in [-103.9f32, -103.0, -100.0, -90.0, -87.4] {
        assert!(native::exp(x).is_subnormal(), "x={x}");
    }
}

fn exp_error(x: f32) -> u32 {
    let got = native::exp(black_box(x));
    let expected = (x as f64).exp() as f32;
    if expected.is_nan() {
        assert!(got.is_nan());
        return 0;
    }
    assert!(!got.is_nan(), "exp({x}) unexpectedly NaN");
    if expected == 0.0 || expected.is_infinite() {
        assert_eq!(got.to_bits(), expected.to_bits(), "exp({x}) saturation");
        return 0;
    }
    let ulps = got.to_bits().abs_diff(expected.to_bits());
    assert!(ulps <= 3, "exp({x})={got:e}, reference={expected:e}: {ulps} ulp");
    ulps
}

#[test]
fn exp_dense_full_finite_output_range_matches_f64_reference() {
    let mut worst = 0;
    for i in 0..=1_000_000 {
        let x = (-104.0f64 + i as f64 * (193.0 / 1_000_000.0)) as f32;
        worst = worst.max(exp_error(x));
    }
    eprintln!("full-range exp: 1,000,001 dense samples, maximum {worst} ulp");
}

#[test]
fn exp_range_reduction_and_saturation_neighbors_match_reference() {
    let mut worst = 0;
    for n in -151..=129 {
        for fraction in [0.0f64, 0.5] {
            let center = ((n as f64 + fraction) * std::f64::consts::LN_2) as f32;
            for delta in -32i64..=32 {
                let bits = center.to_bits() as i64 + delta;
                if (0..=u32::MAX as i64).contains(&bits) {
                    worst = worst.max(exp_error(f32::from_bits(bits as u32)));
                }
            }
        }
    }
    for center in [-103.97208404541016f32, 88.72283935546875f32, -87.3365447505531f32] {
        for delta in -256i64..=256 {
            worst = worst.max(exp_error(f32::from_bits((center.to_bits() as i64 + delta) as u32)));
        }
    }
    eprintln!("full-range exp boundary neighborhoods: maximum {worst} ulp");
}

#[test]
fn exp_pseudorandom_representations_match_reference() {
    let mut state = 0x9e37_79b9u32;
    let mut worst = 0;
    for _ in 0..500_000 {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        worst = worst.max(exp_error(f32::from_bits(state)));
    }
    eprintln!("full-range exp: 500,000 representation samples, maximum {worst} ulp");
}
