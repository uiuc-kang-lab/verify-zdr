//! Host-only validation harness. Intentionally reads weights and writes logits.
//! This example is not the confidential serving boundary.
use confined_inference::{
    decoder::{DecodeError, Decoder},
    qwen3::*,
};
use std::{
    fs::File,
    io::{BufRead, BufReader, BufWriter, Read, Write},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 && args.len() != 5 {
        return Err(
            "usage: qwen_logits WEIGHTS.f32 INPUTS.txt OUTPUT_DIRECTORY [POSITIONS.txt]".into(),
        );
    }
    let mut reader = BufReader::new(File::open(&args[1])?);
    if reader.get_ref().metadata()?.len() != WEIGHT_BYTES_F32 as u64 {
        return Err("incorrect weight file size".into());
    }
    let mut weights = vec![0.0f32; PARAMETERS];
    let mut buffer = vec![0u8; 1024 * 1024];
    for chunk in weights.chunks_mut(buffer.len() / 4) {
        let bytes = &mut buffer[..chunk.len() * 4];
        reader.read_exact(bytes)?;
        for (out, bytes) in chunk.iter_mut().zip(bytes.chunks_exact(4)) {
            *out = f32::from_le_bytes(bytes.try_into()?);
        }
    }
    let cases: Vec<Vec<usize>> = BufReader::new(File::open(&args[2])?)
        .lines()
        .map(|line| {
            line?
                .split_whitespace()
                .map(|v| v.parse().map_err(std::io::Error::other))
                .collect()
        })
        .collect::<Result<_, std::io::Error>>()?;
    let selected: Option<Vec<Vec<usize>>> = if args.len() == 5 {
        let rows: Vec<Vec<usize>> = BufReader::new(File::open(&args[4])?)
            .lines()
            .map(|line| {
                line?
                    .split_whitespace()
                    .map(|v| v.parse().map_err(std::io::Error::other))
                    .collect()
            })
            .collect::<Result<_, std::io::Error>>()?;
        if rows.len() != cases.len() {
            return Err("position case count mismatch".into());
        }
        for (row, case) in rows.iter().zip(&cases) {
            if row.windows(2).any(|w| w[0] >= w[1]) || row.iter().any(|&i| i >= case.len()) {
                return Err("positions must be sorted, distinct and within input".into());
            }
        }
        Some(rows)
    } else {
        None
    };
    let capacity = cases.iter().map(Vec::len).max().ok_or("no cases")?;
    if capacity == 0 || capacity > CONTEXT {
        return Err("invalid context length".into());
    }
    let plan = workspace_plan(capacity, 0, usize::MAX).ok_or("invalid workspace budget")?;
    let mut cache = vec![0x7fc0_1234; plan.cache_words];
    assert!(matches!(
        Decoder::new(&weights, &mut [], 0),
        Err(DecodeError::Context)
    ));
    assert!(matches!(
        Decoder::new(&weights, &mut [], CONTEXT + 1),
        Err(DecodeError::Context)
    ));
    assert!(matches!(
        Decoder::new(&weights, &mut [], 1),
        Err(DecodeError::Cache)
    ));
    let mut decoder = Decoder::new(&weights, &mut cache, capacity).unwrap();
    let mut logits = vec![0.0; VOCAB];
    std::fs::create_dir_all(&args[3])?;
    for (i, tokens) in cases.iter().enumerate() {
        decoder.reset();
        let mut output = BufWriter::new(File::create(format!("{}/{i}.f32", args[3]))?);
        let start = std::time::Instant::now();
        for (position, &token) in tokens.iter().enumerate() {
            // Exercise rejected calls interleaved with valid calls. The reference
            // comparison catches any accidental advancement or cache corruption.
            let old_logits = logits.clone();
            assert_eq!(decoder.step(VOCAB, &mut logits), Err(DecodeError::Token));
            assert_eq!(logits, old_logits);
            let mut short = [123.0f32];
            assert_eq!(decoder.step(token, &mut short), Err(DecodeError::Output));
            assert_eq!(short, [123.0]);
            decoder
                .step(token, &mut logits)
                .map_err(|e| format!("decode error: {e:?}"))?;
            if selected
                .as_ref()
                .is_none_or(|rows| rows[i].binary_search(&position).is_ok())
            {
                for value in &logits {
                    output.write_all(&value.to_le_bytes())?;
                }
            }
        }
        if tokens.len() == capacity {
            let old_logits = logits.clone();
            assert_eq!(decoder.step(0, &mut logits), Err(DecodeError::Context));
            assert_eq!(logits, old_logits);
        }
        output.flush()?;
        eprintln!(
            "case {i}: {} tokens in {:.2}s",
            tokens.len(),
            start.elapsed().as_secs_f64()
        );
    }
    decoder.reset();
    drop(decoder);
    assert!(cache.iter().all(|&word| word == 0));
    Ok(())
}
