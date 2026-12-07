#![cfg(feature = "decoder")]
//! Runtime accuracy and exceptional-representation checks supplement the proofs.
use confined_inference::attention_kernels::{accumulate, dot_keys, softmax};

fn observed(value: f32) -> u32 {
    if value.is_nan() { 0x7fc0_0000 } else { value.to_bits() }
}

#[test]
fn cache_word_dot_and_accumulation_preserve_native_rounding() {
    let q = [1.5, -2.0, 0.125, 8.0];
    let keys = [2.0f32.to_bits(), 0.25f32.to_bits(), (-4.0f32).to_bits(), 0.5f32.to_bits()];
    assert_eq!(dot_keys(&q, &keys).to_bits(), 6.0f32.to_bits());
    assert_eq!(dot_keys(&[], &[]).to_bits(), 0.0f32.to_bits());
    let mut out = [1.0, -1.0, 10.0, 0.0];
    accumulate(&mut out, &keys, 0.5);
    assert_eq!(out, [2.0, -0.875, 8.0, 0.25]);
}

#[test]
fn changing_nan_payloads_in_cache_does_not_change_observations() {
    let q = [1.0, 2.0, -3.0, 0.0];
    let left = [1.0f32.to_bits(), 0x7fc0_1234, 0x7f80_0001, 0x8000_0000];
    let right = [1.0f32.to_bits(), 0xffc0_5678, 0xff80_0001, 0x8000_0000];
    assert_eq!(observed(dot_keys(&q, &left)), observed(dot_keys(&q, &right)));
    let mut a = [1.0, f32::from_bits(0xffc0_ffff), 0.0, -0.0];
    let mut b = [1.0, f32::from_bits(0x7f80_0001), 0.0, -0.0];
    accumulate(&mut a, &left, 0.5);
    accumulate(&mut b, &right, 0.5);
    assert_eq!(a.map(observed), b.map(observed));
}

#[test]
fn softmax_matches_high_precision_on_wide_and_shifted_scores() {
    let cases: &[&[f32]] = &[
        &[0.0], &[0.0, -0.0, 0.0], &[1.0, 2.0, -3.0, 0.5],
        &[1000.0, 1001.0, 999.0], &[-1000.0, -1001.0, -999.0],
        &[0.0, -20.0, -80.0, -100.0],
    ];
    for &scores in cases {
        let mut actual = scores.to_vec();
        softmax(&mut actual);
        let maximum = scores.iter().copied().map(f64::from).fold(f64::NEG_INFINITY, f64::max);
        let expected: Vec<_> = scores.iter().map(|&x| (f64::from(x) - maximum).exp()).collect();
        let sum: f64 = expected.iter().sum();
        for (&actual, numerator) in actual.iter().zip(expected) {
            let expected = numerator / sum;
            assert!(actual.is_finite());
            assert!((f64::from(actual) - expected).abs() <= 2e-7 + 2e-6 * expected,
                "scores={scores:?}: {actual} != {expected}");
        }
    }
}

#[test]
fn softmax_exceptional_inputs_have_payload_independent_outputs() {
    let cases = [
        ([1.0, f32::from_bits(0x7f80_0001), -1.0], [1.0, f32::from_bits(0xffc0_abcd), -1.0]),
        ([f32::INFINITY, 0.0, -1.0], [f32::INFINITY, 0.0, -1.0]),
        ([f32::NEG_INFINITY; 3], [f32::NEG_INFINITY; 3]),
    ];
    for (mut left, mut right) in cases {
        softmax(&mut left);
        softmax(&mut right);
        assert_eq!(left.map(observed), right.map(observed));
        assert!(left.iter().all(|x| x.is_nan()));
    }
}
