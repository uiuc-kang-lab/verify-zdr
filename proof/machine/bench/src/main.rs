//! Small native arithmetic call-overhead measurement, not model throughput.
use confined_inference::native_float::{add, mul};
use std::{hint::black_box, time::Instant};

fn main() {
    let a: Vec<f32> = (0..4096).map(|i| (i % 23) as f32 * 0.001).collect();
    let b: Vec<f32> = (0..4096).map(|i| (i % 29) as f32 * 0.002).collect();
    let mut runs = Vec::new();
    let mut final_bits = 0;
    for _ in 0..7 {
        let start = Instant::now();
        let mut result = 0.0;
        for _ in 0..1024 {
            let (a, b) = (black_box(&a), black_box(&b));
            let mut sum = 0.0;
            for i in 0..a.len() {
                sum = add(sum, mul(a[i], b[i]));
            }
            result = add(result, black_box(sum));
        }
        final_bits = black_box(result).to_bits();
        runs.push(start.elapsed().as_nanos());
    }
    runs.sort();
    println!("{{\"machine_assurance\":{},\"median_nanoseconds\":{},\"operations_per_run\":8389632,\"result_bits\":{},\"runs\":{:?}}}",
        cfg!(feature = "machine-assurance"), runs[3], final_bits, runs);
}
