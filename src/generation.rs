//! Bounded, allocation-free greedy generation for the Qwen decoder.
//!
//! The production entry calls the verified greedy runner and actual decoder.
//! Its proof is conditional on the native arithmetic model and a callable
//! cancellation callback. It makes no physical-erasure or side-channel claim.
use crate::decoder::{DecodeError, Decoder};
use crate::qwen3::VOCAB;
#[cfg(test)]
use crate::session::Session;
use vstd::prelude::*;

verus! {

/// Stop IDs from the pinned Qwen3-0.6B generation configuration.
pub const EOS_TOKENS: [u32; 2] = [151_643, 151_645];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Options {
    /// Maximum returned token count, including a returned EOS token.
    pub max_new_tokens: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StopReason {
    Eos,
    OutputLimit,
    ContextLimit,
    /// Cancellation discards partial output and returns `generated == 0`.
    Cancelled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Completion {
    /// Initialized output prefix. EOS, when produced, is included.
    pub generated: usize,
    pub stop_reason: StopReason,
}

#[derive(Debug, PartialEq, Eq)]
pub enum GenerationError {
    EmptyPrompt,
    PromptTooLong,
    /// At least one prompt ID is outside the model vocabulary.
    InvalidToken,
    /// `output.len()` is smaller than `max_new_tokens`.
    OutputBuffer,
    /// Logits must have exactly one float per vocabulary entry.
    LogitsBuffer,
    /// The decoder produced a NaN or an infinity.
    NonFiniteLogit,
    Decode(DecodeError),
}

} // verified public value types

verus! {
/// Verified ordinary-return entry for request-path composition.
/// Runs a fresh, single-sequence request using caller-owned buffers.
///
/// The prompt must be nonempty, contain only valid IDs, and fit in the decoder's
/// capacity. Prompt plus returned tokens never exceeds that capacity. `output`
/// must accommodate `options.max_new_tokens`; `logits` must have length `VOCAB`.
/// EOS is checked only for newly generated tokens, not tokens in the prompt.
/// The lowest token ID wins equal-logit ties.
///
/// The cancellation callback is polled before forward passes and before token
/// selection. A forward pass itself cannot be interrupted. Cancellation returns
/// `Ok` with `StopReason::Cancelled`, zero generated tokens, and cleared output.
///
/// Decoder state and the entire logits buffer are logically cleared before and
/// after every ordinary return, including validation errors. Output is cleared at entry;
/// successful EOS/limit stops retain only the generated prefix. Errors and
/// cancellation clear the whole output on ordinary return. The immutable prompt
/// remains caller-owned and is not cleared. With `panic = "abort"`, unwinding
/// cleanup does not occur. None of these clears guarantees physical erasure.
pub fn generate_checked<F: FnMut() -> bool>(
    decoder: &mut Decoder<'_>, prompt: &[u32], output: &mut [u32], logits: &mut [f32],
    options: Options, cancelled: F,
) -> (result: Result<Completion, GenerationError>)
    requires crate::native_float::native_model(), old(decoder).valid(), forall|f:F| f.requires(()),
    ensures final(decoder).valid(), final(decoder).position()==0, final(decoder).written().len()==0,
        final(decoder).model_weights()==old(decoder).model_weights(),final(decoder).limit()==old(decoder).limit(),
        final(output).len()==old(output).len(),final(logits).len()==old(logits).len(),
        forall|i:int| 0<=i<final(logits).len() ==> f32_to_bits(#[trigger] final(logits)@[i])==0,
        match result {
            Ok(c)=>crate::generation_verified::authorized(old(decoder).model_weights(),prompt@,
                options.max_new_tokens,old(decoder).limit(),final(output)@,c)
                && crate::generation_verified::checked_choices(old(decoder).model_weights(),prompt@,c.generated as nat),
            Err(e)=>(crate::generation_verified::valid_buffers(prompt@,old(decoder).limit(),options.max_new_tokens,
                old(output).len() as nat,old(logits).len() as nat) ==> e==GenerationError::NonFiniteLogit)
                && (forall|i:int| 0<=i<final(output).len() ==> #[trigger] final(output)@[i]==0)
                && (e==GenerationError::NonFiniteLogit ==> crate::generation_verified::numerical_failure(
                    old(decoder).model_weights(),prompt@,options.max_new_tokens)),
        },
{
    crate::generation_verified::generate(decoder,prompt,output,logits,options,cancelled)
}
}

/// Compatibility entry preserving cleanup when a caller's callback unwinds.
/// Production request composition uses `generate_checked` under panic-abort;
/// the verified contract covers ordinary return, not destructor execution.
pub fn generate(
    decoder:&mut Decoder<'_>,prompt:&[u32],output:&mut[u32],logits:&mut[f32],
    options:Options,cancelled:impl FnMut()->bool,
) -> Result<Completion,GenerationError> {
    let mut guard=ConcreteRequest { decoder,output,logits,returned:false };
    let result=generate_checked(guard.decoder,prompt,guard.output,guard.logits,options,cancelled);
    guard.returned=true;
    result
}
struct ConcreteRequest<'a,'w> {
    decoder:&'a mut Decoder<'w>,output:&'a mut[u32],logits:&'a mut[f32],returned:bool,
}
impl Drop for ConcreteRequest<'_,'_> {
    fn drop(&mut self) {
        if !self.returned {
            self.decoder.reset();
            self.logits.fill(0.0);
            self.output.fill(0);
        }
    }
}

// This private seam allows lifecycle testing without loading the 2.2 GiB model.
// Public callers can only use the concrete Decoder through generate().
#[cfg(test)]
trait Backend {
    fn capacity(&self) -> usize;
    fn vocabulary(&self) -> usize;
    fn reset(&mut self);
    fn step(&mut self, token: usize, logits: &mut [f32]) -> Result<(), DecodeError>;
}

#[cfg(test)]
impl Backend for Decoder<'_> {
    fn capacity(&self) -> usize {
        Decoder::capacity(self)
    }
    fn vocabulary(&self) -> usize {
        VOCAB
    }
    fn reset(&mut self) {
        Decoder::reset(self)
    }
    fn step(&mut self, token: usize, logits: &mut [f32]) -> Result<(), DecodeError> {
        Decoder::step(self, token, logits)
    }
}

#[cfg(test)]
struct Request<'a, B: Backend> {
    backend: &'a mut B,
    output: Session<'a>,
    logits: &'a mut [f32],
    preserve_output: bool,
}

#[cfg(test)]
impl<B: Backend> Drop for Request<'_, B> {
    fn drop(&mut self) {
        self.backend.reset();
        self.logits.fill(0.0);
        if !self.preserve_output {
            self.output.finish();
        }
    }
}

#[cfg(test)]
fn generate_with<B: Backend>(
    backend: &mut B,
    prompt: &[u32],
    output: &mut [u32],
    logits: &mut [f32],
    options: Options,
    mut cancelled: impl FnMut() -> bool,
) -> Result<Completion, GenerationError> {
    let output_capacity = output.len();
    let mut output = Session::new(output);
    // Establish a zero tail, then begin a fresh initialized-prefix history.
    output.finish();
    output.begin();
    let mut request = Request {
        backend,
        output,
        logits,
        preserve_output: false,
    };
    request.backend.reset();
    request.logits.fill(0.0);
    let result = run(
        request.backend,
        prompt,
        &mut request.output,
        output_capacity,
        request.logits,
        options,
        &mut cancelled,
    );
    request.preserve_output = matches!(
        result,
        Ok(Completion {
            stop_reason: StopReason::Eos | StopReason::OutputLimit | StopReason::ContextLimit,
            ..
        })
    );
    result
}

#[cfg(test)]
fn completion(generated: usize, stop_reason: StopReason) -> Result<Completion, GenerationError> {
    Ok(Completion {
        generated,
        stop_reason,
    })
}

#[cfg(test)]
fn run<B: Backend>(
    backend: &mut B,
    prompt: &[u32],
    output: &mut Session<'_>,
    output_capacity: usize,
    logits: &mut [f32],
    options: Options,
    cancelled: &mut impl FnMut() -> bool,
) -> Result<Completion, GenerationError> {
    if prompt.is_empty() {
        return Err(GenerationError::EmptyPrompt);
    }
    if prompt.len() > backend.capacity() {
        return Err(GenerationError::PromptTooLong);
    }
    if prompt
        .iter()
        .any(|&token| token as usize >= backend.vocabulary())
    {
        return Err(GenerationError::InvalidToken);
    }
    if output_capacity < options.max_new_tokens {
        return Err(GenerationError::OutputBuffer);
    }
    if logits.len() != backend.vocabulary() {
        return Err(GenerationError::LogitsBuffer);
    }
    if cancelled() {
        return completion(0, StopReason::Cancelled);
    }
    if options.max_new_tokens == 0 {
        return completion(0, StopReason::OutputLimit);
    }
    if prompt.len() == backend.capacity() {
        return completion(0, StopReason::ContextLimit);
    }
    for &token in prompt {
        if cancelled() {
            return completion(0, StopReason::Cancelled);
        }
        backend
            .step(token as usize, logits)
            .map_err(GenerationError::Decode)?;
    }
    let mut generated = 0;
    loop {
        if cancelled() {
            return completion(0, StopReason::Cancelled);
        }
        let token = first_max(logits)?;
        output.append(token).map_err(|_| GenerationError::OutputBuffer)?;
        generated += 1;
        if EOS_TOKENS.contains(&token) {
            return completion(generated, StopReason::Eos);
        }
        if generated == options.max_new_tokens {
            return completion(generated, StopReason::OutputLimit);
        }
        if generated == backend.capacity() - prompt.len() {
            return completion(generated, StopReason::ContextLimit);
        }
        if cancelled() {
            return completion(0, StopReason::Cancelled);
        }
        backend
            .step(token as usize, logits)
            .map_err(GenerationError::Decode)?;
    }
}

#[cfg(test)]
fn first_max(logits: &[f32]) -> Result<u32, GenerationError> {
    let mut best = 0;
    let mut value = f32::NEG_INFINITY;
    for (token, &score) in logits.iter().enumerate() {
        if !score.is_finite() {
            return Err(GenerationError::NonFiniteLogit);
        }
        if score > value {
            best = token;
            value = score;
        }
    }
    Ok(best as u32)
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::{vec, vec::Vec};

    struct Mock {
        capacity: usize,
        vocabulary: usize,
        reset_count: usize,
        position: usize,
        next: Vec<u32>,
        seen: Vec<usize>,
        fail_at: Option<usize>,
        bad_score: Option<f32>,
    }
    impl Mock {
        fn new(capacity: usize, next: &[u32]) -> Self {
            Self {
                capacity,
                vocabulary: 8,
                reset_count: 0,
                position: 91,
                next: next.to_vec(),
                seen: Vec::new(),
                fail_at: None,
                bad_score: None,
            }
        }
    }
    impl Backend for Mock {
        fn capacity(&self) -> usize {
            self.capacity
        }
        fn vocabulary(&self) -> usize {
            self.vocabulary
        }
        fn reset(&mut self) {
            self.position = 0;
            self.reset_count += 1;
        }
        fn step(&mut self, token: usize, logits: &mut [f32]) -> Result<(), DecodeError> {
            assert!(self.position < self.capacity);
            self.seen.push(token);
            logits.fill(-1.0);
            let next = self.next[self.position];
            self.position += 1;
            logits[next as usize] = 1.0;
            if let Some(score) = self.bad_score {
                logits[0] = score;
            }
            if self.fail_at == Some(self.position - 1) {
                return Err(DecodeError::Token);
            }
            Ok(())
        }
    }

    fn invoke(
        backend: &mut Mock,
        prompt: &[u32],
        output: &mut [u32],
        max: usize,
    ) -> Result<Completion, GenerationError> {
        let mut logits = vec![5.0; backend.vocabulary];
        let result = generate_with(
            backend,
            prompt,
            output,
            &mut logits,
            Options {
                max_new_tokens: max,
            },
            || false,
        );
        assert_eq!(backend.position, 0);
        assert!(logits.iter().all(|x| x.to_bits() == 0));
        result
    }

    #[test]
    fn independent_feedback_and_clean_output_tail() {
        let mut model = Mock::new(8, &[4, 5, 6, 7]);
        let mut output = [99; 6];
        assert_eq!(
            invoke(&mut model, &[1, 2], &mut output, 3),
            completion(3, StopReason::OutputLimit)
        );
        assert_eq!(output, [5, 6, 7, 0, 0, 0]);
        assert_eq!(model.seen, [1, 2, 5, 6]);
        assert_eq!(model.reset_count, 2);
    }

    #[test]
    fn both_model_eos_ids_stop_and_are_included() {
        for eos in EOS_TOKENS {
            let mut model = Mock::new(8, &[eos]);
            model.vocabulary = VOCAB;
            let mut output = [99; 4];
            assert_eq!(
                invoke(&mut model, &[3], &mut output, 4),
                completion(1, StopReason::Eos)
            );
            assert_eq!(output, [eos, 0, 0, 0]);
            assert_eq!(model.seen, [3]);
        }
    }

    #[test]
    fn eos_in_prompt_does_not_stop_generation() {
        let mut model = Mock::new(8, &[4]);
        model.vocabulary = VOCAB;
        let mut output = [99];
        assert_eq!(
            invoke(&mut model, &[EOS_TOKENS[0]], &mut output, 1),
            completion(1, StopReason::OutputLimit)
        );
        assert_eq!(output, [4]);
    }

    #[test]
    fn context_counts_returned_tokens_and_never_overflows() {
        for capacity in 1..=8 {
            for prompt_len in 1..=capacity {
                let mut model = Mock::new(capacity, &[3; 8]);
                let mut output = [99; 10];
                assert_eq!(
                    invoke(&mut model, &vec![1; prompt_len], &mut output, 10),
                    completion(capacity - prompt_len, StopReason::ContextLimit)
                );
                assert!(output[..capacity - prompt_len].iter().all(|&x| x == 3));
                assert!(output[capacity - prompt_len..].iter().all(|&x| x == 0));
                if capacity == prompt_len {
                    assert!(model.seen.is_empty());
                }
            }
        }
    }

    #[test]
    fn zero_generation_limit_skips_inference() {
        let mut model = Mock::new(8, &[]);
        let mut output = [99; 3];
        assert_eq!(
            invoke(&mut model, &[1], &mut output, 0),
            completion(0, StopReason::OutputLimit)
        );
        assert!(model.seen.is_empty());
        assert_eq!(output, [0; 3]);
    }

    #[test]
    fn validation_rejects_before_inference_and_clears_buffers() {
        let cases = [
            (&[][..], 2, 2, 8, GenerationError::EmptyPrompt),
            (&[1; 9][..], 2, 2, 8, GenerationError::PromptTooLong),
            (&[8][..], 2, 2, 8, GenerationError::InvalidToken),
            (&[1][..], 1, 2, 8, GenerationError::OutputBuffer),
            (&[1][..], 2, 2, 9, GenerationError::LogitsBuffer),
        ];
        for (prompt, output_len, max_new_tokens, logits_len, error) in cases {
            let mut model = Mock::new(8, &[]);
            let mut output = vec![99; output_len];
            let mut logits = vec![99.0; logits_len];
            assert_eq!(
                generate_with(
                    &mut model,
                    prompt,
                    &mut output,
                    &mut logits,
                    Options { max_new_tokens },
                    || false,
                ),
                Err(error)
            );
            assert!(model.seen.is_empty());
            assert_eq!(model.position, 0);
            assert_eq!(model.reset_count, 2);
            assert!(output.iter().all(|&x| x == 0));
            assert!(logits.iter().all(|x| x.to_bits() == 0));
        }
    }

    #[test]
    fn backend_failure_after_partial_generation_discards_output() {
        let mut model = Mock::new(8, &[3, 4]);
        model.fail_at = Some(1);
        let mut output = [99; 3];
        assert_eq!(
            invoke(&mut model, &[1], &mut output, 3),
            Err(GenerationError::Decode(DecodeError::Token))
        );
        assert_eq!(model.seen, [1, 3]);
        assert_eq!(output, [0; 3]);
    }

    #[test]
    fn rejects_all_nonfinite_scores_and_clears() {
        for bad_score in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
            let mut model = Mock::new(8, &[3]);
            model.bad_score = Some(bad_score);
            let mut output = [99; 3];
            assert_eq!(
                invoke(&mut model, &[1], &mut output, 3),
                Err(GenerationError::NonFiniteLogit)
            );
            assert_eq!(output, [0; 3]);
        }
    }

    #[test]
    fn cancellation_at_every_poll_discards_partial_output() {
        // One entry poll, two prefill polls, three selection polls, two decode
        // polls: every possible cancellation site in this request is exercised.
        for cancel_at in 0..8 {
            let mut model = Mock::new(8, &[3, 4, 5, 6]);
            let mut output = [99; 3];
            let mut logits = [99.0; 8];
            let mut polls = 0;
            assert_eq!(
                generate_with(
                    &mut model,
                    &[1, 2],
                    &mut output,
                    &mut logits,
                    Options { max_new_tokens: 3 },
                    || {
                        let result = polls == cancel_at;
                        polls += 1;
                        result
                    },
                ),
                completion(0, StopReason::Cancelled)
            );
            assert_eq!(output, [0; 3]);
            assert_eq!(logits, [0.0; 8]);
            assert_eq!(model.position, 0);
            assert_eq!(model.reset_count, 2);
        }
    }

    #[test]
    fn unwinding_cancellation_callback_runs_cleanup() {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        let mut model = Mock::new(8, &[3, 4, 5]);
        let mut output = [99; 3];
        let mut logits = [99.0; 8];
        let mut polls = 0;
        let result = catch_unwind(AssertUnwindSafe(|| {
            let _ = generate_with(
                &mut model,
                &[1],
                &mut output,
                &mut logits,
                Options { max_new_tokens: 3 },
                || {
                    polls += 1;
                    assert!(polls < 4);
                    false
                },
            );
        }));
        assert!(result.is_err());
        assert_eq!(model.seen, [1]);
        assert_eq!(output, [0; 3]);
        assert_eq!(logits, [0.0; 8]);
        assert_eq!(model.position, 0);
        assert_eq!(model.reset_count, 2);
    }

    #[test]
    fn successive_requests_do_not_reuse_cache_or_output() {
        let mut model = Mock::new(8, &[3, 4, 5]);
        let mut output = [99; 3];
        assert_eq!(
            invoke(&mut model, &[1], &mut output, 3),
            completion(3, StopReason::OutputLimit)
        );
        assert_eq!(output, [3, 4, 5]);
        assert_eq!(
            invoke(&mut model, &[2], &mut output, 1),
            completion(1, StopReason::OutputLimit)
        );
        assert_eq!(output, [3, 0, 0]);
        assert_eq!(model.reset_count, 4);
    }

    #[test]
    fn lowest_id_wins_ties_including_signed_zero() {
        assert_eq!(first_max(&[-3.0, 1.0, 1.0]), Ok(1));
        assert_eq!(first_max(&[-0.0, 0.0]), Ok(0));
        assert_eq!(first_max(&[0.0, -0.0]), Ok(0));
        assert_eq!(first_max(&[-2.0, -3.0, -4.0]), Ok(0));
    }
}
