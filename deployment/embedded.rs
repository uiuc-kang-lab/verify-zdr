//! Host demonstration of a self-contained model executable, not a TEE transport.
//! All tokenizer/model data are linked into this file; no model files are opened.
use confined_inference::{decoder::Decoder, generation::Options, qwen3::*, text, tokenizer};
use std::io::{self, Read, Write};

// This is the only unsafe boundary in embedded packaging. The build script
// verifies the exact byte count/hash, emits this immutable symbol into a
// read-only section, and links that object into this executable. No casts,
// writable aliases, initialization code, or dynamic library symbols are used.
unsafe extern "C" {
    static qwen_weights: [u8; PARAMETERS * 2];
}
fn model_bytes() -> &'static [u8] {
    // SAFETY: supplied exclusively by build-embedded.py's checked linker object.
    unsafe { &qwen_weights }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Exercise an explicit stack budget; this is not a peak-stack measurement.
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| run().map_err(|e| e.to_string()))?
        .join()
        .map_err(|_| "inference worker panicked")?
        .map_err(Into::into)
}
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let max_new_tokens = std::env::args()
        .nth(1)
        .map(|s| s.parse::<usize>())
        .transpose()?
        .unwrap_or(32);
    if max_new_tokens > CONTEXT {
        return Err("output token limit exceeds context".into());
    }
    // Bounded host adapter: stdin contains one UTF8 user message (up to 16 KiB).
    let mut input = String::new();
    io::stdin().take(16385).read_to_string(&mut input)?;
    if input.len() > 16384 {
        return Err("input exceeds 16 KiB".into());
    }
    let plan = workspace_plan(CONTEXT, max_new_tokens, KV_BYTES_F32 + CONTEXT * 4)
        .ok_or("workspace exceeds configured cache/output budget")?;
    let mut workspace = vec![0u32; plan.total_words];
    let (cache, generated) = workspace.split_at_mut(plan.output_start);
    let mut decoder = Decoder::from_bf16_bytes(model_bytes(), cache, CONTEXT)
        .map_err(|e| format!("decoder: {e:?}"))?;
    let mut template = vec![0u8; 32768];
    let scratch_len =
        tokenizer::scratch_capacity(template.len()).map_err(|e| format!("scratch: {e:?}"))?;
    let mut scratch = vec![0u32; scratch_len];
    let mut normalized = vec![0u8; scratch_len];
    let mut prompt = vec![0u32; CONTEXT];
    let mut logits = vec![0.0; VOCAB];
    let mut output = vec![0u8; 65536];
    let start = std::time::Instant::now();
    let completion = text::chat_bounded(
        &mut decoder,
        None,
        &input,
        text::Buffers {
            template: &mut template,
            prompt_tokens: &mut prompt,
            generated_tokens: generated,
            tokenizer_scratch: &mut scratch,
            normalized: &mut normalized,
            logits: &mut logits,
        },
        &mut output,
        text::Limits {
            max_input_bytes: 16384,
            max_prompt_tokens: CONTEXT,
            max_output_bytes: 65536,
        },
        Options { max_new_tokens },
        || false,
    )
    .map_err(|e| format!("chat: {e:?}"))?;
    io::stdout().write_all(&output[..completion.bytes])?;
    io::stdout().write_all(b"\n")?;
    eprintln!(
        "{} tokens; {:?}; {:.3}s",
        completion.tokens,
        completion.stop_reason,
        start.elapsed().as_secs_f64()
    );
    // Inputs are owned by this demo, not the core. This only clears logical bytes.
    output.fill(0);
    Ok(())
}
