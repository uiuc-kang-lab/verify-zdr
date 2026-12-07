//! Runtime checks complement the proof; they do not establish its native-model premise.
use native_float_proof_prototype::session::Session;
use native_float_proof_prototype::{add, cached_roundtrip, dot, exp_reduced, mul, observe};
use std::hint::black_box;

const EDGE_BITS: &[u32] = &[
    0x0000_0000,
    0x8000_0000, // Signed zeros remain distinct observations.
    0x0000_0001,
    0x8000_0001, // Smallest subnormals.
    0x007f_ffff,
    0x807f_ffff, // Largest subnormals.
    0x0080_0000,
    0x8080_0000, // Smallest normals.
    0x3f7f_ffff,
    0x3f80_0000,
    0x3f80_0001,
    0xbf7f_ffff,
    0xbf80_0000,
    0xbf80_0001,
    0x7f7f_ffff,
    0xff7f_ffff, // Largest finite magnitudes.
    0x7f80_0000,
    0xff80_0000, // Infinities.
    0x7fc0_0000,
    0x7fc0_0001,
    0x7fff_ffff, // Quiet NaNs.
    0xffc0_0000,
    0xffc0_0001,
    0xffff_ffff,
    0x7f80_0001,
    0x7fa0_1234,
    0x7fbf_ffff, // Signaling NaNs.
    0xff80_0001,
    0xffa0_1234,
    0xffbf_ffff,
];

fn other_nan(value: f32) -> f32 {
    if value.is_nan() {
        f32::from_bits((value.to_bits() ^ 0x8040_0000) | 1)
    } else {
        value
    }
}

fn baseline_dot(weights: &[f32], input: &[f32]) -> f32 {
    let mut sum = 0.0f32;
    for i in 0..input.len() {
        sum += weights[i] * input[i];
    }
    sum
}

#[test]
fn observation_quotients_only_nan_representations() {
    for &bits in EDGE_BITS {
        let value = f32::from_bits(bits);
        let expected = if value.is_nan() { None } else { Some(bits) };
        assert_eq!(observe(value), expected, "bits={bits:08x}");
    }
    assert_ne!(observe(0.0), observe(-0.0));
    assert_ne!(observe(f32::INFINITY), observe(f32::NEG_INFINITY));
    assert_ne!(observe(1.0), observe(f32::from_bits(1.0f32.to_bits() + 1)));
}

#[test]
fn native_arithmetic_preserves_nan_equivalence_on_edge_corpus() {
    for &a_bits in EDGE_BITS {
        for &b_bits in EDGE_BITS {
            let a = f32::from_bits(a_bits);
            let b = f32::from_bits(b_bits);
            let a_other = other_nan(a);
            let b_other = other_nan(b);
            // Each call remains a separate runtime computation. Payload equality
            // is intentionally not required for NaN arithmetic results.
            assert_eq!(
                observe(add(black_box(a), black_box(b))),
                observe(add(black_box(a_other), black_box(b_other))),
                "add: {a_bits:08x}, {b_bits:08x}"
            );
            assert_eq!(
                observe(mul(black_box(a), black_box(b))),
                observe(mul(black_box(a_other), black_box(b_other))),
                "mul: {a_bits:08x}, {b_bits:08x}"
            );
            assert_eq!(observe(add(black_box(a), black_box(b))), observe(a + b));
            assert_eq!(observe(mul(black_box(a), black_box(b))), observe(a * b));
        }
    }
}

#[test]
fn dot_checks_shapes_and_exceptional_sequences() {
    assert!(dot(&[1.0], &[]).is_err());
    assert!(dot(&[], &[1.0]).is_err());
    assert_eq!(dot(&[], &[]).unwrap().to_bits(), 0.0f32.to_bits());
    let cases = [
        ([f32::MAX, f32::MAX, 0.0, 0.0], [2.0, -2.0, 0.0, 0.0]),
        ([f32::MIN_POSITIVE; 4], [f32::from_bits(1); 4]),
        ([0.0, -0.0, 0.0, -0.0], [1.0, 1.0, -1.0, -1.0]),
        ([1.0, -1.0, 1.0, -1.0], [1.0; 4]),
        ([0.0, 1.0, 2.0, 3.0], [f32::INFINITY, 1.0, 1.0, 1.0]),
        ([f32::INFINITY, f32::NEG_INFINITY, 0.0, 0.0], [1.0; 4]),
    ];
    for (weights, input) in cases {
        assert_eq!(
            observe(dot(&weights, &input).unwrap()),
            observe(baseline_dot(&weights, &input))
        );
    }
    for &bits in EDGE_BITS {
        for index in 0..8 {
            let mut left = [1.0f32; 8];
            left[index] = f32::from_bits(bits);
            let right = left.map(other_nan);
            let input = [0.0, -0.0, 1.0, -1.0, f32::MIN_POSITIVE, 2.0, 0.5, 1.0];
            assert_eq!(
                observe(dot(black_box(&left), &input).unwrap()),
                observe(dot(black_box(&right), &input).unwrap())
            );
            assert_eq!(
                observe(dot(&left, &input).unwrap()),
                observe(baseline_dot(&left, &input))
            );
        }
    }
}

#[test]
fn dot_matches_native_baseline_for_generated_bit_patterns() {
    let mut state = 0x6d2b_79f5u32;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        f32::from_bits(state)
    };
    for _ in 0..256 {
        let weights = std::array::from_fn::<_, 64, _>(|_| next());
        let input = std::array::from_fn::<_, 64, _>(|_| next());
        assert_eq!(
            observe(dot(black_box(&weights), black_box(&input)).unwrap()),
            observe(baseline_dot(black_box(&weights), black_box(&input)))
        );
        let other_weights = weights.map(other_nan);
        let other_input = input.map(other_nan);
        assert_eq!(
            observe(dot(&weights, &input).unwrap()),
            observe(dot(&other_weights, &other_input).unwrap())
        );
    }
}

#[test]
fn cache_roundtrip_ignores_poisoned_backing_and_active_history() {
    for capacity in [1, 3, 17] {
        for history in 0..5 {
            for &bits in EDGE_BITS {
                let mut storage = vec![0xa5a5_5a5a; capacity];
                {
                    let mut cache = Session::new(&mut storage);
                    if history != 0 {
                        cache.begin();
                        let used = match history {
                            1 => 0,
                            2 => 1,
                            _ => capacity,
                        };
                        for index in 0..used {
                            cache
                                .append(0xdead_beefu32.wrapping_add(index as u32))
                                .unwrap();
                        }
                        if history == 4 {
                            cache.finish();
                        }
                    }
                    let value = f32::from_bits(bits);
                    assert_eq!(cached_roundtrip(&mut cache, value).to_bits(), bits);
                    assert!(cache.read(0).is_err());
                    assert!(cache.initialized_range(0, 1).is_err());
                    // Reuse the same owner after both successful completion and
                    // a newly active request; even signaling NaN bits survive.
                    cache.begin();
                    cache.append(0x1234_5678).unwrap();
                    assert_eq!(cached_roundtrip(&mut cache, value).to_bits(), bits);
                }
                assert!(storage.iter().all(|&word| word == 0));
            }
        }
    }
}

#[test]
fn reduced_exp_is_accurate_only_on_its_documented_interval() {
    let mut maximum_relative_error = 0.0f64;
    for index in 0..=8192 {
        let x = (-0.35 + 0.7 * index as f64 / 8192.0) as f32;
        let expected = (x as f64).exp();
        let actual = exp_reduced(x) as f64;
        let relative_error = (actual - expected).abs() / expected;
        maximum_relative_error = maximum_relative_error.max(relative_error);
        assert!(
            relative_error <= 1.0e-6,
            "x={x:?}, actual={actual:?}, expected={expected:?}, relative_error={relative_error:?}"
        );
    }
    for x in [0.0f32, -0.0, f32::from_bits(1), -f32::from_bits(1)] {
        assert_eq!(exp_reduced(x), 1.0);
    }
    eprintln!("reduced-exp maximum relative error on 8193 samples: {maximum_relative_error:e}");
}

#[test]
fn reduced_exp_respects_nan_quotient_without_a_full_exp_accuracy_claim() {
    for &bits in EDGE_BITS {
        let x = f32::from_bits(bits);
        assert_eq!(
            observe(exp_reduced(black_box(x))),
            observe(exp_reduced(black_box(other_nan(x)))),
            "bits={bits:08x}"
        );
    }
}
