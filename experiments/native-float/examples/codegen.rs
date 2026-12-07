//! Small retained symbols for comparing proof-erased and ordinary native code.
//! This is a code-generation probe, not a numerical benchmark or TEE executable.
use std::hint::black_box;

#[no_mangle]
#[inline(never)]
pub extern "C" fn prototype_dot_64(weights: &[f32; 64], input: &[f32; 64]) -> f32 {
    match native_float_proof_prototype::dot(weights, input) {
        Ok(value) => value,
        Err(_) => 0.0, // Fixed equal lengths make this branch unreachable.
    }
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn baseline_dot_64(weights: &[f32; 64], input: &[f32; 64]) -> f32 {
    let mut sum = 0.0f32;
    let mut i = 0usize;
    while i < 64 {
        let product = weights[i] * input[i];
        sum += product;
        i += 1;
    }
    sum
}

fn main() {
    let weights = black_box([1.0f32; 64]);
    let input = black_box([0.25f32; 64]);
    let checked = black_box(prototype_dot_64(&weights, &input));
    let baseline = black_box(baseline_dot_64(&weights, &input));
    assert_eq!(checked.to_bits(), baseline.to_bits());
}
