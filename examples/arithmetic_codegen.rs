//! Code-generation probe of the production arithmetic wrappers, not a benchmark
//! or a proof of compiler correctness. Run scripts/check-arithmetic-codegen.py.
use confined_inference::native_float as native;
use std::hint::black_box;

#[no_mangle]
#[inline(never)]
pub extern "C" fn integrated_dot_64(weights: &[f32; 64], input: &[f32; 64]) -> f32 {
    let mut sum = 0.0f32;
    for i in 0..64 { sum = native::add(sum, native::mul(weights[i], input[i])); }
    sum
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn baseline_dot_64(weights: &[f32; 64], input: &[f32; 64]) -> f32 {
    let mut sum = 0.0f32;
    for i in 0..64 { sum += weights[i] * input[i]; }
    sum
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn integrated_lanes_64(weights: &[f32; 64], input: &[f32; 64]) -> f32 {
    let mut sums = [0.0f32; 8];
    for group in 0..8 {
        for lane in 0..8 {
            let index = group * 8 + lane;
            sums[lane] = native::add(sums[lane], native::mul(weights[index], input[index]));
        }
    }
    let mut sum = 0.0f32;
    for value in sums { sum = native::add(sum, value); }
    sum
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn baseline_lanes_64(weights: &[f32; 64], input: &[f32; 64]) -> f32 {
    let mut sums = [0.0f32; 8];
    for group in 0..8 {
        for lane in 0..8 {
            let index = group * 8 + lane;
            sums[lane] += weights[index] * input[index];
        }
    }
    let mut sum = 0.0f32;
    for value in sums { sum += value; }
    sum
}

fn main() {
    let weights = black_box([1.0f32; 64]);
    let input = black_box([0.25f32; 64]);
    assert_eq!(black_box(integrated_dot_64(&weights, &input)).to_bits(),
        black_box(baseline_dot_64(&weights, &input)).to_bits());
    assert_eq!(black_box(integrated_lanes_64(&weights, &input)).to_bits(),
        black_box(baseline_lanes_64(&weights, &input)).to_bits());
}
