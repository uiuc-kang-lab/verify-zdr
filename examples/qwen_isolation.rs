//! Host-only real-model request reuse checks. All messages are public fixtures.
//! Equality on these histories is runtime evidence, not a noninterference proof.
use confined_inference::{
    decoder::Decoder,
    generation::{Options, StopReason},
    qwen3::*,
    text::{self, Buffers, Completion, Limits, TextError},
    tokenizer,
};

const CAPACITY: usize = 128;
const NEW_TOKENS: usize = 4;
const USER: &str = "What is 2 + 2?";
const LIMITS: Limits = Limits {
    max_input_bytes: 1024,
    max_prompt_tokens: CAPACITY,
    max_output_bytes: 1024,
};

struct Scratch {
    template: Vec<u8>,
    prompt: Vec<u32>,
    generated: Vec<u32>,
    scratch: Vec<u32>,
    normalized: Vec<u8>,
    logits: Vec<f32>,
    output: Vec<u8>,
}
impl Scratch {
    fn new() -> Self {
        let n = tokenizer::scratch_capacity(2048).unwrap();
        Self {
            template: vec![0; 2048],
            prompt: vec![0; CAPACITY],
            generated: vec![0; NEW_TOKENS],
            scratch: vec![0; n],
            normalized: vec![0; n],
            logits: vec![0.0; VOCAB],
            output: vec![0; 1024],
        }
    }
    fn poison(&mut self, seed: u32) {
        self.template.fill(seed as u8);
        self.prompt.fill(seed);
        self.generated.fill(seed);
        self.scratch.fill(seed);
        self.normalized.fill(seed as u8);
        self.logits.fill(f32::from_bits(0x7fc0_0000 | seed));
        self.output.fill(seed as u8);
    }
    fn chat(
        &mut self,
        decoder: &mut Decoder<'_>,
        user: &str,
        limits: Limits,
        cancel_at: Option<usize>,
    ) -> Snapshot {
        let mut polls = 0;
        let result = text::chat_bounded(
            decoder,
            None,
            user,
            Buffers {
                template: &mut self.template,
                prompt_tokens: &mut self.prompt,
                generated_tokens: &mut self.generated,
                tokenizer_scratch: &mut self.scratch,
                normalized: &mut self.normalized,
                logits: &mut self.logits,
            },
            &mut self.output,
            limits,
            Options {
                max_new_tokens: NEW_TOKENS,
            },
            || {
                let cancelled = cancel_at == Some(polls);
                polls += 1;
                cancelled
            },
        );
        assert!(self
            .template
            .iter()
            .chain(&self.normalized)
            .all(|&v| v == 0));
        assert!(self
            .prompt
            .iter()
            .chain(&self.generated)
            .chain(&self.scratch)
            .all(|&v| v == 0));
        assert!(self.logits.iter().all(|v| v.to_bits() == 0));
        let retained = match &result {
            Ok(c) if c.stop_reason != StopReason::Cancelled => c.bytes,
            _ => 0,
        };
        assert!(self.output[retained..].iter().all(|&v| v == 0));
        Snapshot {
            result,
            output: self.output.clone(),
            polls,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Snapshot {
    result: Result<Completion, TextError>,
    output: Vec<u8>,
    polls: usize,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    if args.len() != 3 {
        return Err("usage: qwen_isolation WEIGHTS.f32 REPORT.json".into());
    }
    let weights = std::fs::read(&args[1])?;
    let plan = workspace_plan(CAPACITY, 0, usize::MAX).unwrap();
    let mut cache = vec![0; plan.cache_words];
    let mut scratch = Scratch::new();
    let expected = {
        let mut decoder = Decoder::from_le_bytes(&weights, &mut cache, CAPACITY).unwrap();
        scratch.chat(&mut decoder, USER, LIMITS, None)
    };
    assert!(expected.result.as_ref().unwrap().bytes > 0);
    assert!(
        expected.result.as_ref().unwrap().tokens >= 2,
        "late cancellation must occur after a generated token"
    );
    assert!(cache.iter().all(|&word| word == 0));
    let mut cases = Vec::new();
    // Reconstruct with unrelated pre-existing backing words, including NaN bits.
    for seed in [0xdead_beef, 0x7fc0_1234] {
        cache.fill(seed);
        scratch.poison(seed);
        {
            let mut decoder = Decoder::from_le_bytes(&weights, &mut cache, CAPACITY).unwrap();
            assert_eq!(scratch.chat(&mut decoder, USER, LIMITS, None), expected);
        }
        assert!(cache.iter().all(|&word| word == 0));
        cases.push(format!("poisoned-construction-{seed:x}"));
    }
    {
        let mut decoder = Decoder::from_le_bytes(&weights, &mut cache, CAPACITY).unwrap();
        // Reuse the same decoder, including a cache left live by raw forward calls.
        for token in [1, 42, 151643] {
            decoder.step(token, &mut scratch.logits).unwrap();
        }
        scratch.poison(0x1234);
        assert_eq!(scratch.chat(&mut decoder, USER, LIMITS, None), expected);
        cases.push("live-decoder-prefix".into());
        for history in 0..6 {
            scratch.poison(0x1000 + history);
            let (limits, cancel_at) = match history {
                1 => (
                    Limits {
                        max_input_bytes: 0,
                        ..LIMITS
                    },
                    None,
                ),
                2 => (
                    Limits {
                        max_output_bytes: 0,
                        ..LIMITS
                    },
                    None,
                ),
                3 => (LIMITS, Some(0)),
                4 => (LIMITS, Some(2)),
                5 => (LIMITS, Some(expected.polls - 1)),
                _ => (LIMITS, None),
            };
            // Use the same prompt for late cancellation so the poll schedule is exact.
            let user = if history == 5 {
                USER
            } else {
                "Name two planets."
            };
            let previous = scratch.chat(&mut decoder, user, limits, cancel_at);
            match history {
                0 => {
                    assert!(previous.result.is_ok());
                }
                1 => assert_eq!(previous.result, Err(TextError::InputTooLong)),
                2 => {
                    assert!(matches!(previous.result, Err(TextError::Tokenizer(_))));
                }
                _ => {
                    let c = previous.result.unwrap();
                    assert_eq!(c.stop_reason, StopReason::Cancelled);
                    assert_eq!((c.bytes, c.tokens), (0, 0));
                }
            }
            // Keep prior output in place, as a real buffer pool would.
            assert_eq!(scratch.chat(&mut decoder, USER, LIMITS, None), expected);
            cases.push(
                [
                    "successful-response",
                    "input-rejection",
                    "output-rejection",
                    "cancel-entry",
                    "cancel-prefill",
                    "cancel-partial-output",
                ][history as usize]
                    .into(),
            );
        }
    }
    assert!(cache.iter().all(|&word| word == 0));
    let names = cases
        .iter()
        .map(|s| format!("\"{s}\""))
        .collect::<Vec<_>>()
        .join(",");
    std::fs::write(&args[2], format!(
        "{{\"passed\":true,\"cases\":[{names}],\"comparisons\":{},\"response_and_status_identical\":true,\"scratch_and_output_tails_zero\":true,\"cache_zero_after_drop\":true}}\n",
        cases.len()))?;
    println!(
        "PASS: {} real-Qwen request histories match a fresh request exactly",
        cases.len()
    );
    Ok(())
}
