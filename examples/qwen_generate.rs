//! Host-only validation harness for the Rust greedy-generation API.
//! Deliberately persists public fixture tokens; not a confidential entry point.
use confined_inference::{
    decoder::Decoder,
    generation::{generate, Options, StopReason},
    qwen3::*,
};
use std::{
    fs::File,
    io::{BufRead, BufReader, Read, Write},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 6 && args.len() != 7 {
        return Err("usage: qwen_generate WEIGHTS.f32 INPUTS.txt OUTPUT_DIR MAX_NEW CAPACITY [CANCEL_AT_POLL]".into());
    }
    let max_new_tokens: usize = args[4].parse()?;
    let capacity: usize = args[5].parse()?;
    let cancel_at: Option<usize> = args.get(6).map(|v| v.parse()).transpose()?;
    if max_new_tokens > CONTEXT || capacity == 0 || capacity > CONTEXT {
        return Err("invalid generation or context limit".into());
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
    let cases: Vec<Vec<u32>> = BufReader::new(File::open(&args[2])?)
        .lines()
        .map(|line| {
            line?
                .split_whitespace()
                .map(|value| value.parse().map_err(std::io::Error::other))
                .collect()
        })
        .collect::<Result<_, std::io::Error>>()?;
    let plan = workspace_plan(capacity, max_new_tokens, usize::MAX)
        .ok_or("invalid workspace budget")?;
    let mut workspace = vec![0x7fc0_1234u32; plan.total_words];
    let (cache, output) = workspace.split_at_mut(plan.output_start);
    let mut decoder = Decoder::new(&weights, cache, capacity)
        .map_err(|error| format!("decoder construction: {error:?}"))?;
    let mut logits = vec![f32::NAN; VOCAB];
    std::fs::create_dir_all(&args[3])?;
    for (index, prompt) in cases.iter().enumerate() {
        // Unused capacity deliberately starts nonzero to catch stale tails.
        output.fill(u32::MAX);
        logits.fill(f32::from_bits(0xffc0_1111));
        let mut polls = 0usize;
        let start = std::time::Instant::now();
        let result = generate(&mut decoder, prompt, output, &mut logits,
            Options { max_new_tokens }, || {
                let cancelled = cancel_at.is_some_and(|at| polls >= at);
                polls += 1;
                cancelled
            });
        let elapsed = start.elapsed().as_secs_f64();
        assert!(logits.iter().all(|value| value.to_bits() == 0));
        let (generated, status, stop_reason, error) = match result {
            Ok(completion) => {
                if completion.stop_reason == StopReason::Cancelled {
                    assert_eq!(completion.generated, 0);
                }
                (completion.generated, "ok", format!("\"{:?}\"", completion.stop_reason), "null".to_string())
            }
            Err(error) => (0, "error", "null".to_string(), format!("\"{error:?}\"")),
        };
        assert!(output[generated..].iter().all(|&value| value == 0));
        let mut tokens_file = File::create(format!("{}/{index}.tokens", args[3]))?;
        for (position, token) in output[..generated].iter().enumerate() {
            if position > 0 { write!(tokens_file, " ")?; }
            write!(tokens_file, "{token}")?;
        }
        writeln!(tokens_file)?;
        std::fs::write(format!("{}/{index}.json", args[3]), format!(
            "{{\"status\":\"{status}\",\"generated\":{generated},\"stop_reason\":{stop_reason},\"error\":{error},\"cancellation_polls\":{polls},\"elapsed_seconds\":{elapsed},\"output_logits_cleanup_checked\":true}}\n"
        ))?;
        eprintln!("generation case {index}: {generated} tokens, {status}, {stop_reason}, {elapsed:.2}s");
    }
    drop(decoder);
    assert!(cache.iter().all(|&word| word == 0));
    std::fs::write(format!("{}/summary.json", args[3]),
        "{\"cache_zero_after_decoder_drop\":true}\n")?;
    Ok(())
}
