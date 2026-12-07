#![cfg(feature = "decoder")]
use confined_inference::{decoder_attention, layered_cache::LayeredCache};

fn fill(cache: &mut LayeredCache<'_>, nan_word: Option<u32>) {
    cache.begin();
    for position in 0..2 {
        for layer in 0..28 {
            let mut record = [0u32; 2048];
            for head in 0..8 {
                for channel in 0..128 {
                    record[head * 128 + channel] = (channel as f32 / 128.0).to_bits();
                    record[1024 + head * 128 + channel] = (head as f32 + 2.0 * position as f32).to_bits();
                }
            }
            if let Some(word) = nan_word { record[0] = word; }
            cache.append(layer, &record).unwrap();
            if position == 1 && layer == 0 { return; }
        }
    }
}

fn observed(value: f32) -> u32 {
    if value.is_nan() { 0x7fc0_0000 } else { value.to_bits() }
}

#[test]
fn full_attention_replaces_poisoned_scratch_and_uses_grouped_cache_heads() {
    let mut words = vec![0x7fc0_dead; 2 * 28 * 2048];
    let mut cache = LayeredCache::new(&mut words, 28, 2, 2048).unwrap();
    fill(&mut cache, None);
    let query = [0.0f32; 2048];
    let mut scores = [f32::from_bits(0x7fc0_beef), 99.0, -0.0, 123.0];
    let mut out = [f32::from_bits(0xff80_0001); 2048];
    decoder_attention::run(&cache, 0, 1, &query, &mut scores, &mut out).unwrap();
    for head in 0..16 {
        assert!(out[head * 128..(head + 1) * 128].iter().all(|&value| value == (head / 2 + 1) as f32));
    }
    assert_eq!(scores[0..2], [0.5, 0.5]);
    assert_eq!(scores[2].to_bits(), (-0.0f32).to_bits());
    assert_eq!(scores[3], 123.0);
    cache.finish();
    drop(cache);
    assert!(words.iter().all(|&word| word == 0));
}

#[test]
fn full_attention_ignores_old_histories_and_nan_payload_differences() {
    let mut left_words = vec![0x1111_1111; 2 * 28 * 2048];
    let mut right_words = vec![0xffff_ffff; 2 * 28 * 2048];
    let mut left = LayeredCache::new(&mut left_words, 28, 2, 2048).unwrap();
    let mut right = LayeredCache::new(&mut right_words, 28, 2, 2048).unwrap();
    // Leave different live histories, then begin the same current request.
    left.begin();
    left.append(0, &[0x1234_5678; 2048]).unwrap();
    right.begin();
    right.append(0, &[0xdead_beef; 2048]).unwrap();
    right.append(1, &[0xffff_ffff; 2048]).unwrap();
    fill(&mut left, Some(0x7f80_0001));
    fill(&mut right, Some(0xffc0_abcd));
    let query = [0.0f32; 2048];
    let mut a_scores = [99.0; 2];
    let mut b_scores = [-99.0; 2];
    let mut a_out = [100.0; 2048];
    let mut b_out = [-100.0; 2048];
    decoder_attention::run(&left, 0, 1, &query, &mut a_scores, &mut a_out).unwrap();
    decoder_attention::run(&right, 0, 1, &query, &mut b_scores, &mut b_out).unwrap();
    assert_eq!(a_out.map(observed), b_out.map(observed));
    assert!(a_out[..256].iter().all(|x| x.is_nan()));
    assert!(a_out[256..].iter().all(|x| x.is_finite()));
    assert_eq!(a_scores.map(observed), b_scores.map(observed));
    left.finish();
    right.finish();
}
