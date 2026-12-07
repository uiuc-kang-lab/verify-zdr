//! Compare verified production weight loops with their original arithmetic order.
//! Run: cargo run --release --example weights_bench
//! Uses generated public fixtures only. Timings are measurements, not proof.
use confined_inference::native_float;
#[cfg(feature = "oblivious-embeddings")]
use confined_inference::embedding;
#[path = "../src/weights.rs"]
mod weights;
use weights::Weights;
use std::hint::black_box;
use std::time::Instant;

#[inline(never)]
fn production(weights: Weights<'_>, x: &[f32], y: &mut [f32]) {
    weights.matvec(x, y);
}

// Original implementation retained verbatim except for its free-function form.
#[inline(never)]
fn baseline(weights: Weights<'_>, x: &[f32], y: &mut [f32]) {
        debug_assert_eq!(x.len() % 8, 0);
        debug_assert_eq!(weights.len(), x.len() * y.len());
        match weights {
            Weights::Native(w) => {
                for (row, out) in w.chunks_exact(x.len()).zip(y.iter_mut()) {
                    let mut sums = [0.0f32; 8];
                    for (a, b) in row.chunks_exact(8).zip(x.chunks_exact(8)) {
                        for j in 0..8 {
                            sums[j] += a[j] * b[j];
                        }
                    }
                    *out = sums.iter().sum();
                }
            }
            Weights::LittleEndian(w) => {
                for (row, out) in w.chunks_exact(x.len() * 4).zip(y.iter_mut()) {
                    let mut sums = [0.0f32; 8];
                    for (a, b) in row.chunks_exact(32).zip(x.chunks_exact(8)) {
                        for j in 0..8 {
                            let k = j * 4;
                            let value = f32::from_le_bytes([a[k], a[k + 1], a[k + 2], a[k + 3]]);
                            sums[j] += value * b[j];
                        }
                    }
                    *out = sums.iter().sum();
                }
            }
            Weights::BFloat16(w) => {
                for (row, out) in w.chunks_exact(x.len() * 2).zip(y.iter_mut()) {
                    let mut sums = [0.0f32; 8];
                    for (a, b) in row.chunks_exact(16).zip(x.chunks_exact(8)) {
                        for j in 0..8 {
                            let k = j * 2;
                            let bits = (u16::from_le_bytes([a[k], a[k + 1]]) as u32) << 16;
                            sums[j] += f32::from_bits(bits) * b[j];
                        }
                    }
                    *out = sums.iter().sum();
                }
            }
        }
    }

fn elapsed(f: fn(Weights<'_>, &[f32], &mut [f32]), weights: Weights<'_>, x: &[f32], output: &mut [f32]) -> f64 {
    let start = Instant::now();
    for _ in 0..100 {
        f(black_box(weights), black_box(x), black_box(output));
    }
    start.elapsed().as_secs_f64() * 1000.0
}

fn main() {
    let mut native = vec![0.0f32; 1024 * 1024];
    let mut bf16 = vec![0u8; native.len() * 2];
    let mut fp32 = vec![0u8; native.len() * 4];
    for (i, value) in native.iter_mut().enumerate() {
        let word = 0x3e00u16 + (i % 256) as u16;
        *value = f32::from_bits((word as u32) << 16);
        bf16[2 * i..2 * i + 2].copy_from_slice(&word.to_le_bytes());
        fp32[4 * i..4 * i + 4].copy_from_slice(&value.to_le_bytes());
    }
    let x: Vec<f32> = (0..1024).map(|i| (i % 31) as f32 / 128.0).collect();
    let mut old = vec![f32::NAN; 1024];
    let mut new = vec![f32::NEG_INFINITY; 1024];
    println!(r#"{{"architecture":"{}","rows":1024,"columns":1024,"iterations":100,"measurements":["#, std::env::consts::ARCH);
    for (format_index, (name, weights)) in [
        ("native", Weights::Native(&native)),
        ("little_endian", Weights::LittleEndian(&fp32)),
        ("bfloat16", Weights::BFloat16(&bf16)),
    ].into_iter().enumerate() {
        baseline(weights, &x, &mut old);
        production(weights, &x, &mut new);
        assert!(old.iter().zip(&new).all(|(a, b)| a.to_bits() == b.to_bits()));
        let mut before = [0.0f64; 5];
        let mut after = [0.0f64; 5];
        for trial in 0..5 {
            if trial % 2 == 0 {
                before[trial] = elapsed(baseline, weights, &x, &mut old);
                after[trial] = elapsed(production, weights, &x, &mut new);
            } else {
                after[trial] = elapsed(production, weights, &x, &mut new);
                before[trial] = elapsed(baseline, weights, &x, &mut old);
            }
        }
        let mut before_sorted = before;
        let mut after_sorted = after;
        before_sorted.sort_by(f64::total_cmp);
        after_sorted.sort_by(f64::total_cmp);
        println!(r#"{}{{"format":"{}","bit_identical":true,"baseline_ms":{:?},"verified_ms":{:?},"median_ratio":{}}}"#,
            if format_index == 0 { "" } else { "," }, name, before, after,
            after_sorted[2] / before_sorted[2]);
    }
    println!("]}}");
}
