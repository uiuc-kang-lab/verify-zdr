//! Differential replay on a public prompt with the measured BF16 checkpoint.
use confined_inference::{decoder::Decoder, generation, qwen3, tokenizer, v3_decode, v3_prompt};
use std::{env, fs, time::Instant};

fn main() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    if args.len() != 3 { return Err("usage: v3_compare MODEL.bf16 PUBLIC_PROMPT".into()); }
    let weights = fs::read(&args[1]).map_err(|e| e.to_string())?;
    let mut ids = [0; v3_prompt::PREFILL_SLOTS];
    let used = v3_prompt::prepare(&args[2], &mut ids).map_err(|e| format!("{e:?}"))?;
    let capacity = v3_prompt::PREFILL_SLOTS + 2;
    let plan = qwen3::workspace_plan(capacity, 2, usize::MAX).ok_or("workspace capacity")?;
    let mut cache = vec![0; plan.cache_words];
    let mut logits = vec![0.0; qwen3::VOCAB];
    let mut decoder = Decoder::from_bf16_bytes(&weights, &mut cache, capacity)
        .map_err(|e| format!("{e:?}"))?;
    let mut reference = [0; 2];
    let completion = generation::generate(&mut decoder, &ids[..used], &mut reference, &mut logits,
        generation::Options { max_new_tokens: 2 }, || false).map_err(|e| format!("{e:?}"))?;
    let start = Instant::now();
    let reply = v3_decode::generate(&mut decoder, &ids, used, &mut logits);
    let elapsed = start.elapsed();
    assert!(reply.valid);
    assert_eq!(reply.count as usize, completion.generated);
    assert_eq!([reply.first, reply.second], reference);
    assert!(logits.iter().all(|x| x.to_bits() == 0));
    drop(decoder);
    assert!(cache.iter().all(|&x| x == 0));
    let mut answer = [0; 1024];
    let bytes = tokenizer::decode(&reference[..completion.generated], &mut answer, true)
        .map_err(|e| format!("{e:?}"))?;
    println!("prompt_tokens={used} rounds={} output={reference:?} answer={:?} elapsed={elapsed:?}",
        v3_prompt::PREFILL_SLOTS + 1, String::from_utf8_lossy(&answer[..bytes]));
    Ok(())
}
