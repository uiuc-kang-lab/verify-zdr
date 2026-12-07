//! Bounded single-turn chat using the pinned tokenizer and non-thinking template.
//! All temporary buffers belong to the caller; this module has no I/O or heap.
use crate::{decoder::Decoder, generation, tokenizer};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

pub struct Buffers<'a> {
    pub template: &'a mut [u8],
    pub prompt_tokens: &'a mut [u32],
    pub generated_tokens: &'a mut [u32],
    pub tokenizer_scratch: &'a mut [u32],
    pub normalized: &'a mut [u8],
    pub logits: &'a mut [f32],
}
/// Public allocation capacities are part of the request policy, never old data.
pub struct Shape {
    pub template: nat, pub prompt: nat, pub generated: nat,
    pub scratch: nat, pub normalized: nat, pub logits: nat,
}
impl Buffers<'_> {
    pub open spec fn shape(&self) -> Shape {
        Shape { template:self.template@.len(),prompt:self.prompt_tokens@.len(),
            generated:self.generated_tokens@.len(),scratch:self.tokenizer_scratch@.len(),
            normalized:self.normalized@.len(),logits:self.logits@.len() }
    }
    pub open spec fn clean(&self) -> bool {
        &&& forall|i:int| 0<=i<self.template.len() ==> #[trigger] self.template@[i]==0
        &&& forall|i:int| 0<=i<self.prompt_tokens.len() ==> #[trigger] self.prompt_tokens@[i]==0
        &&& forall|i:int| 0<=i<self.generated_tokens.len() ==> #[trigger] self.generated_tokens@[i]==0
        &&& forall|i:int| 0<=i<self.tokenizer_scratch.len() ==> #[trigger] self.tokenizer_scratch@[i]==0
        &&& forall|i:int| 0<=i<self.normalized.len() ==> #[trigger] self.normalized@[i]==0
        &&& forall|i:int| 0<=i<self.logits.len() ==> f32_to_bits(#[trigger] self.logits@[i])==0
    }
    pub fn clear(&mut self)
        ensures final(self).shape()==old(self).shape(),final(self).clean(),
    {
        tokenizer::clear_u8(self.template);
        crate::generation_verified::clear(self.prompt_tokens);
        crate::generation_verified::clear(self.generated_tokens);
        crate::generation_verified::clear(self.tokenizer_scratch);
        tokenizer::clear_u8(self.normalized);
        crate::reset(self.logits);
    }
}
#[derive(Debug, PartialEq, Eq)]
pub enum TextError {
    /// Combined system/user UTF8 byte count exceeds the request policy.
    InputTooLong,
    /// The formatted, tokenized prompt exceeds the request policy.
    PromptTooLong,
    Tokenizer(tokenizer::TokenizerError),
    Generation(generation::GenerationError),
}
/// Public per-request limits, applied independently of caller buffer capacities.
///
/// Input bytes bound tokenizer work before normalization/BPE; its worst case is
/// quadratic in input length. Prompt tokens include the chat template. Output
/// bytes bound only the retained response, not internal generated token storage;
/// `generation::Options::max_new_tokens` separately bounds generated tokens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    pub max_input_bytes: usize,
    pub max_prompt_tokens: usize,
    pub max_output_bytes: usize,
}
#[derive(Debug, PartialEq, Eq)]
pub struct Completion {
    pub bytes: usize,
    pub tokens: usize,
    pub stop_reason: generation::StopReason,
}
} // verified text value types

// Private seam for lifecycle tests without allocating model-sized weights.
#[cfg(test)]
trait Backend {
    fn reset(&mut self);
    fn generate(
        &mut self,
        prompt: &[u32],
        output: &mut [u32],
        logits: &mut [f32],
        options: generation::Options,
        cancelled: impl FnMut() -> bool,
    ) -> Result<generation::Completion, generation::GenerationError>;
}
#[cfg(test)]
impl Backend for Decoder<'_> {
    fn reset(&mut self) {
        Decoder::reset(self);
    }
    fn generate(
        &mut self,
        prompt: &[u32],
        output: &mut [u32],
        logits: &mut [f32],
        options: generation::Options,
        cancelled: impl FnMut() -> bool,
    ) -> Result<generation::Completion, generation::GenerationError> {
        generation::generate(self, prompt, output, logits, options, cancelled)
    }
}
#[cfg(test)]
struct Request<'a, 'c, B: Backend> {
    decoder: &'a mut B,
    buffers: Buffers<'c>,
    output: &'a mut [u8],
    preserve: bool,
}
#[cfg(test)]
impl<B: Backend> Drop for Request<'_, '_, B> {
    fn drop(&mut self) {
        self.decoder.reset();
        self.buffers.clear();
        if !self.preserve {
            self.output.fill(0);
        }
    }
}
/// Generates one response using a single optional system message and user message.
///
/// All scratch and decoder state are logically reset on return/unwind. Success
/// retains UTF8 in output[..bytes], with a zero tail; errors/cancellation erase
/// output. Immutable input strings remain caller-owned. This is not secure
/// physical erasure. Literal Qwen control tokens in input are recognized, as in
/// the reference tokenizer; this API does not enforce prompt trust/role isolation.
/// Decode errors (including padded model IDs without tokenizer entries) are
/// returned rather than silently omitting unknown output. Tools and multi-turn
/// history are not part of this initial chat interface.
///
/// This compatibility entry bounds formatted text, prompt tokens and response
/// bytes by their buffer capacities. Services should use [`chat_bounded`] with fixed public
/// limits rather than accepting client-selected allocation sizes as policy.
pub fn chat(
    decoder: &mut Decoder<'_>,
    system: Option<&str>,
    user: &str,
    buffers: Buffers<'_>,
    output: &mut [u8],
    options: generation::Options,
    cancelled: impl FnMut() -> bool,
) -> Result<Completion, TextError> {
    let limits=Limits { max_input_bytes:usize::MAX,
        max_prompt_tokens:buffers.prompt_tokens.len(),max_output_bytes:output.len() };
    chat_bounded(decoder,system,user,buffers,output,limits,options,cancelled)
}

/// Runs a request subject to explicit public resource limits.
///
/// The combined system/user byte count is checked before formatting or
/// tokenization, and the complete prompt token count is checked before invoking
/// inference. Generation retains at most `limits.max_output_bytes` of UTF8 text;
/// a response that does not fit is rejected and the entire output is cleared.
/// Buffers may be smaller than the limits: capacity failures still reject the
/// request and clear all designated state. Limits do not promise constant time.
/// All cleanup and output rules documented for [`chat`] apply here as well.
pub fn chat_bounded(
    decoder: &mut Decoder<'_>,
    system: Option<&str>,
    user: &str,
    buffers: Buffers<'_>,
    output: &mut [u8],
    limits: Limits,
    options: generation::Options,
    cancelled: impl FnMut() -> bool,
) -> Result<Completion, TextError> {
    let mut guard=ConcreteRequest { decoder,buffers,output,returned:false };
    let result=chat_bounded_checked(guard.decoder,system,user,&mut guard.buffers,guard.output,
        limits,options,cancelled);
    guard.returned=true;
    result
}

// This destructor is only the compatibility API's unwind fallback. All normal
// cleanup is performed by the checked body; the production service aborts on
// panic and does not rely on destructor execution for its proof.
struct ConcreteRequest<'a,'c,'w> {
    decoder:&'a mut Decoder<'w>,buffers:Buffers<'c>,output:&'a mut[u8],returned:bool,
}
impl Drop for ConcreteRequest<'_,'_,'_> {
    fn drop(&mut self) {
        if !self.returned {
            self.decoder.reset(); self.buffers.clear(); self.output.fill(0);
        }
    }
}

#[cfg(test)]
fn chat_with<B: Backend>(
    decoder: &mut B,
    system: Option<&str>,
    user: &str,
    buffers: Buffers<'_>,
    output: &mut [u8],
    options: generation::Options,
    cancelled: impl FnMut() -> bool,
) -> Result<Completion, TextError> {
    let limits = Limits {
        // The formatter already rejects input that cannot fit the template
        // buffer, before tokenization. Preserve that legacy error behavior.
        max_input_bytes: usize::MAX,
        max_prompt_tokens: buffers.prompt_tokens.len(),
        max_output_bytes: output.len(),
    };
    chat_bounded_with(
        decoder, system, user, buffers, output, limits, options, cancelled,
    )
}

#[cfg(test)]
fn chat_bounded_with<B: Backend>(
    decoder: &mut B,
    system: Option<&str>,
    user: &str,
    buffers: Buffers<'_>,
    output: &mut [u8],
    limits: Limits,
    options: generation::Options,
    cancelled: impl FnMut() -> bool,
) -> Result<Completion, TextError> {
    let mut request = Request {
        decoder,
        buffers,
        output,
        preserve: false,
    };
    request.decoder.reset();
    request.buffers.clear();
    request.output.fill(0);
    let input_bytes = user
        .len()
        .checked_add(system.map_or(0, str::len))
        .ok_or(TextError::InputTooLong)?;
    if input_bytes > limits.max_input_bytes {
        return Err(TextError::InputTooLong);
    }
    let n = tokenizer::format_chat(system, user, request.buffers.template)
        .map_err(TextError::Tokenizer)?;
    // format_chat copies only UTF8 strings and ASCII template fragments.
    let template = core::str::from_utf8(&request.buffers.template[..n])
        .map_err(|_| TextError::Tokenizer(tokenizer::TokenizerError::InvalidToken))?;
    let count = tokenizer::encode(
        template,
        request.buffers.prompt_tokens,
        request.buffers.tokenizer_scratch,
        request.buffers.normalized,
    )
    .map_err(TextError::Tokenizer)?;
    if count > limits.max_prompt_tokens {
        return Err(TextError::PromptTooLong);
    }
    let completion = request
        .decoder
        .generate(
            &request.buffers.prompt_tokens[..count],
            request.buffers.generated_tokens,
            request.buffers.logits,
            options,
            cancelled,
        )
        .map_err(TextError::Generation)?;
    let output_capacity = core::cmp::min(request.output.len(), limits.max_output_bytes);
    let bytes = tokenizer::decode(
        &request.buffers.generated_tokens[..completion.generated],
        &mut request.output[..output_capacity],
        true,
    )
    .map_err(TextError::Tokenizer)?;
    request.preserve = completion.stop_reason != generation::StopReason::Cancelled;
    Ok(Completion {
        bytes,
        tokens: completion.generated,
        stop_reason: completion.stop_reason,
    })
}

verus! {
/// Successful text can depend only on these current inputs and public sizes.
/// This is an executable-code refinement relation, not a semantic equivalence
/// claim about the upstream Hugging Face tokenizer.
pub open spec fn authorized(weights:Seq<f32>,system:Option<Seq<u8>>,user:Seq<u8>,
    shape:Shape,capacity:int,limits:Limits,options:generation::Options,
    output:Seq<u8>,completion:Completion) -> bool {
    &&& completion.bytes<=output.len()
    &&& completion.bytes<=limits.max_output_bytes
    &&& forall|i:int| completion.bytes<=i<output.len() ==> #[trigger] output[i]==0
    &&& if completion.stop_reason==generation::StopReason::Cancelled {
        completion.bytes==0 && completion.tokens==0
    } else {
        &&& user.len()+match system { Some(s)=>s.len(),None=>0 }<=limits.max_input_bytes
        &&& exists|formatted:Seq<u8>,prompt:Seq<u32>,generated:Seq<u32>|
            pipeline(weights,system,user,shape,capacity,limits,options,output,completion,formatted,prompt,generated)
    }
}

pub open spec fn pipeline(weights:Seq<f32>,system:Option<Seq<u8>>,user:Seq<u8>,
    shape:Shape,capacity:int,limits:Limits,options:generation::Options,
    output:Seq<u8>,completion:Completion,formatted:Seq<u8>,prompt:Seq<u32>,generated:Seq<u32>) -> bool {
    &&& tokenizer::format_model(system,user,shape.template)==Ok(formatted)
    &&& tokenizer::encode_model(formatted,shape.prompt,shape.scratch,shape.normalized)==Ok(prompt)
    &&& prompt.len()<=limits.max_prompt_tokens
    &&& generated.len()==shape.generated
    &&& crate::generation_verified::authorized(weights,prompt,options.max_new_tokens,
        capacity,generated,generation::Completion { generated:completion.tokens,stop_reason:completion.stop_reason })
    &&& tokenizer::decode_model(generated.take(completion.tokens as int),true,
        if output.len()<limits.max_output_bytes { output.len() } else { limits.max_output_bytes as nat })
        ==Ok(output.take(completion.bytes as int))
}

/// Any two successful runs with the same current input, model, and public
/// capacities release the same bytes, regardless of old buffers or callbacks.
pub proof fn success_unique(weights:Seq<f32>,system:Option<Seq<u8>>,user:Seq<u8>,
    shape:Shape,capacity:int,limits:Limits,options:generation::Options,
    left:Seq<u8>,lc:Completion,right:Seq<u8>,rc:Completion)
    requires authorized(weights,system,user,shape,capacity,limits,options,left,lc),
        authorized(weights,system,user,shape,capacity,limits,options,right,rc),left.len()==right.len(),
        lc.stop_reason!=generation::StopReason::Cancelled,rc.stop_reason!=generation::StopReason::Cancelled,
    ensures lc.bytes==rc.bytes,lc.tokens==rc.tokens,left==right,
{
    let (lf,lp,lg)=choose|f:Seq<u8>,p:Seq<u32>,g:Seq<u32>|
        pipeline(weights,system,user,shape,capacity,limits,options,left,lc,f,p,g);
    let (rf,rp,rg)=choose|f:Seq<u8>,p:Seq<u32>,g:Seq<u32>|
        pipeline(weights,system,user,shape,capacity,limits,options,right,rc,f,p,g);
    assert(lf==rf); assert(lp==rp);
    crate::generation_verified::success_unique(weights,lp,options.max_new_tokens,capacity,lg,rg,
        generation::Completion { generated:lc.tokens,stop_reason:lc.stop_reason },
        generation::Completion { generated:rc.tokens,stop_reason:rc.stop_reason });
    assert(left.take(lc.bytes as int)==right.take(rc.bytes as int));
    assert forall|i:int| 0<=i<left.len() implies #[trigger] left[i]==right[i] by {
        if i<lc.bytes {
            assert(left.take(lc.bytes as int)[i]==left[i]);
            assert(right.take(rc.bytes as int)[i]==right[i]);
        }
    }
    assert(left =~= right);
}

/// Checked ordinary-return text path used by the service producer. The ordinary
/// `chat_bounded` API wraps this with a best-effort unwinding cleanup guard.
pub fn chat_bounded_checked<F:FnMut()->bool>(decoder:&mut Decoder,system:Option<&str>,user:&str,
    buffers:&mut Buffers,output:&mut[u8],limits:Limits,options:generation::Options,cancelled:F)
    -> (result:Result<Completion,TextError>)
    requires crate::native_float::native_model(),old(decoder).valid(),forall|f:F| f.requires(()),
    ensures final(decoder).valid(),final(decoder).position()==0,final(decoder).written().len()==0,
        final(decoder).model_weights()==old(decoder).model_weights(),final(decoder).limit()==old(decoder).limit(),
        final(buffers).shape()==old(buffers).shape(),final(buffers).clean(),
        final(output).len()==old(output).len(),
        match result {
            Ok(c)=>authorized(old(decoder).model_weights(),tokenizer::verified_format::system_bytes(system),user.spec_bytes(),
                old(buffers).shape(),old(decoder).limit(),limits,options,final(output)@,c),
            Err(_)=>forall|i:int| 0<=i<final(output).len() ==> #[trigger] final(output)@[i]==0,
        },
{
    decoder.reset(); buffers.clear(); tokenizer::clear_u8(output);
    let result=run_checked(decoder,system,user,buffers,output,limits,options,cancelled);
    if result.is_err() { tokenizer::clear_u8(output); }
    decoder.reset(); buffers.clear();
    result
}

fn run_checked<F:FnMut()->bool>(decoder:&mut Decoder,system:Option<&str>,user:&str,
    buffers:&mut Buffers,output:&mut[u8],limits:Limits,options:generation::Options,cancelled:F)
    -> (result:Result<Completion,TextError>)
    requires crate::native_float::native_model(),old(decoder).valid(),forall|f:F| f.requires(()),
        old(buffers).clean(),forall|i:int| 0<=i<old(output).len() ==> #[trigger] old(output)@[i]==0,
    ensures final(decoder).valid(),final(decoder).model_weights()==old(decoder).model_weights(),
        final(decoder).limit()==old(decoder).limit(),final(buffers).shape()==old(buffers).shape(),
        final(output).len()==old(output).len(),
        match result { Ok(c)=>authorized(old(decoder).model_weights(),tokenizer::verified_format::system_bytes(system),user.spec_bytes(),
                old(buffers).shape(),old(decoder).limit(),limits,options,final(output)@,c),Err(_)=>true },
{
    let system_len=match system { Some(s)=>s.len(),None=>0 };
    let input_bytes=match user.len().checked_add(system_len) {
        Some(n)=>n,None=>return Err(TextError::InputTooLong),
    };
    if input_bytes>limits.max_input_bytes { return Err(TextError::InputTooLong); }
    let n=match tokenizer::format_chat(system,user,buffers.template) {
        Ok(n)=>n,Err(e)=>return Err(TextError::Tokenizer(e)),
    };
    let ghost formatted=buffers.template@.take(n as int);
    let template=match tokenizer::utf8(&buffers.template[..n]) {
        Ok(t)=>t,Err(e)=>return Err(TextError::Tokenizer(e)),
    };
    let count=match tokenizer::encode(template,buffers.prompt_tokens,buffers.tokenizer_scratch,buffers.normalized) {
        Ok(n)=>n,Err(e)=>return Err(TextError::Tokenizer(e)),
    };
    if count>limits.max_prompt_tokens { return Err(TextError::PromptTooLong); }
    let ghost prompt=buffers.prompt_tokens@.take(count as int);
    let completion=match generation::generate_checked(decoder,&buffers.prompt_tokens[..count],
        buffers.generated_tokens,buffers.logits,options,cancelled) {
        Ok(c)=>c,Err(e)=>return Err(TextError::Generation(e)),
    };
    if let generation::StopReason::Cancelled=completion.stop_reason {
        return Ok(Completion { bytes:0,tokens:0,stop_reason:generation::StopReason::Cancelled });
    }
    let ghost generated=buffers.generated_tokens@;
    let output_capacity=if output.len()<limits.max_output_bytes { output.len() } else { limits.max_output_bytes };
    let ghost before_output=output@;
    let bytes=match tokenizer::decode(&buffers.generated_tokens[..completion.generated],&mut output[..output_capacity],true) {
        Ok(n)=>n,Err(e)=>return Err(TextError::Tokenizer(e)),
    };
    let result=Completion { bytes,tokens:completion.generated,stop_reason:completion.stop_reason };
    proof {
        assert(output@.subrange(0,output_capacity as int).take(bytes as int) =~= output@.take(bytes as int));
        assert(tokenizer::format_model(tokenizer::verified_format::system_bytes(system),user.spec_bytes(),old(buffers).shape().template)==Ok(formatted));
        assert(tokenizer::encode_model(formatted,old(buffers).shape().prompt,old(buffers).shape().scratch,
            old(buffers).shape().normalized)==Ok(prompt));
        assert(crate::generation_verified::authorized(old(decoder).model_weights(),prompt,options.max_new_tokens,
            old(decoder).limit(),generated,generation::Completion { generated:result.tokens,stop_reason:result.stop_reason }));
        assert(tokenizer::decode_model(generated.take(result.tokens as int),true,output_capacity as nat)==Ok(output@.take(result.bytes as int)));
        assert(pipeline(old(decoder).model_weights(),tokenizer::verified_format::system_bytes(system),user.spec_bytes(),
            old(buffers).shape(),old(decoder).limit(),limits,options,output@,result,formatted,prompt,generated));
        assert(result.bytes<=output.len());
        assert(result.bytes<=limits.max_output_bytes);
        assert(result.stop_reason!=generation::StopReason::Cancelled);
        assert(user.spec_bytes().len()+match tokenizer::verified_format::system_bytes(system) {
            Some(s)=>s.len(),None=>0 }<=limits.max_input_bytes);
        assert forall|i:int| result.bytes<=i<output.len() implies #[trigger] output@[i]==0 by {
            if i<output_capacity {
                assert(output@.subrange(0,output_capacity as int).skip(bytes as int)[i-bytes]==output@[i]);
            } else {
                assert(output@[i]==before_output[i]);
            }
        }
        assert(exists|f:Seq<u8>,p:Seq<u32>,g:Seq<u32>|
            pipeline(old(decoder).model_weights(),tokenizer::verified_format::system_bytes(system),user.spec_bytes(),
                old(buffers).shape(),old(decoder).limit(),limits,options,output@,result,f,p,g));
        assert(authorized(old(decoder).model_weights(),tokenizer::verified_format::system_bytes(system),user.spec_bytes(),
            old(buffers).shape(),old(decoder).limit(),limits,options,output@,result));
    }
    Ok(result)
}
} // verus!

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use generation::{GenerationError, StopReason};
    use std::{vec, vec::Vec};

    struct Mock {
        resets: usize,
        calls: usize,
        generated: Vec<u32>,
        stop: StopReason,
        fail: bool,
    }
    impl Mock {
        fn new(ids: &[u32]) -> Self {
            Self {
                resets: 0,
                calls: 0,
                generated: ids.to_vec(),
                stop: StopReason::OutputLimit,
                fail: false,
            }
        }
    }
    impl Backend for Mock {
        fn reset(&mut self) {
            self.resets += 1;
        }
        fn generate(
            &mut self,
            prompt: &[u32],
            output: &mut [u32],
            logits: &mut [f32],
            options: generation::Options,
            mut cancelled: impl FnMut() -> bool,
        ) -> Result<generation::Completion, GenerationError> {
            self.calls += 1;
            assert_eq!(prompt[0], tokenizer::IM_START);
            assert!(prompt.contains(&tokenizer::IM_END));
            assert!(prompt.contains(&151667)); // explicit empty thinking prefix
            assert!(self.generated.len() <= options.max_new_tokens);
            output[..self.generated.len()].copy_from_slice(&self.generated);
            logits.fill(99.0);
            if cancelled() {
                // Deliberately poison a cancelled backend's buffer: the outer
                // text guard must clear it regardless of backend behavior.
                return Ok(generation::Completion {
                    generated: 0,
                    stop_reason: StopReason::Cancelled,
                });
            }
            if self.fail {
                return Err(GenerationError::NonFiniteLogit);
            }
            Ok(generation::Completion {
                generated: self.generated.len(),
                stop_reason: self.stop,
            })
        }
    }
    struct Scratch {
        template: Vec<u8>,
        prompt: Vec<u32>,
        generated: Vec<u32>,
        scratch: Vec<u32>,
        normalized: Vec<u8>,
        logits: Vec<f32>,
    }
    impl Scratch {
        fn new() -> Self {
            Self {
                template: vec![99; 1024],
                prompt: vec![99; 256],
                generated: vec![99; 10],
                scratch: vec![99; 4096],
                normalized: vec![99; 4096],
                logits: vec![99.0; 16],
            }
        }
        fn buffers(&mut self) -> Buffers<'_> {
            Buffers {
                template: &mut self.template,
                prompt_tokens: &mut self.prompt,
                generated_tokens: &mut self.generated,
                tokenizer_scratch: &mut self.scratch,
                normalized: &mut self.normalized,
                logits: &mut self.logits,
            }
        }
        fn assert_cleared(&self) {
            assert!(self.template.iter().all(|&x| x == 0));
            assert!(self.prompt.iter().all(|&x| x == 0));
            assert!(self.generated.iter().all(|&x| x == 0));
            assert!(self.scratch.iter().all(|&x| x == 0));
            assert!(self.normalized.iter().all(|&x| x == 0));
            assert!(self.logits.iter().all(|x| x.to_bits() == 0));
        }
    }
    fn options() -> generation::Options {
        generation::Options { max_new_tokens: 10 }
    }

    #[test]
    fn success_retains_only_text_and_reuse_clears_old_tail() {
        let mut mock = Mock::new(&[9707, 0]); // Hello!
        let mut scratch = Scratch::new();
        let mut output = [99; 100];
        assert_eq!(
            chat_with(
                &mut mock,
                Some("Be brief."),
                "Hi",
                scratch.buffers(),
                &mut output,
                options(),
                || false
            ),
            Ok(Completion {
                bytes: 6,
                tokens: 2,
                stop_reason: StopReason::OutputLimit
            })
        );
        assert_eq!(&output[..6], b"Hello!");
        assert!(output[6..].iter().all(|&x| x == 0));
        scratch.assert_cleared();
        mock.generated = vec![0];
        assert_eq!(
            chat_with(
                &mut mock,
                None,
                "Again",
                scratch.buffers(),
                &mut output,
                options(),
                || false
            ),
            Ok(Completion {
                bytes: 1,
                tokens: 1,
                stop_reason: StopReason::OutputLimit
            })
        );
        assert_eq!(output[0], b'!');
        assert!(output[1..].iter().all(|&x| x == 0));
        scratch.assert_cleared();
        assert_eq!(mock.resets, 4);
    }

    #[test]
    fn preprocessing_errors_never_invoke_generation_and_clear_all_buffers() {
        for case in 0..4 {
            let mut mock = Mock::new(&[]);
            let mut scratch = Scratch::new();
            let expected = match case {
                0 => {
                    scratch.template.truncate(1);
                    tokenizer::TokenizerError::OutputTooSmall
                }
                1 => {
                    scratch.prompt.truncate(0);
                    tokenizer::TokenizerError::OutputTooSmall
                }
                2 => {
                    scratch.scratch.truncate(0);
                    tokenizer::TokenizerError::ScratchTooSmall
                }
                _ => {
                    scratch.normalized.truncate(0);
                    tokenizer::TokenizerError::NormalizationTooSmall
                }
            };
            let mut output = [99; 100];
            assert_eq!(
                chat_with(
                    &mut mock,
                    None,
                    "Hi",
                    scratch.buffers(),
                    &mut output,
                    options(),
                    || false
                ),
                Err(TextError::Tokenizer(expected))
            );
            assert_eq!(mock.calls, 0);
            assert_eq!(mock.resets, 2);
            assert_eq!(output, [0; 100]);
            scratch.assert_cleared();
        }
    }

    #[test]
    fn generation_error_discards_partial_tokens_logits_and_text() {
        let mut mock = Mock::new(&[9707]);
        mock.fail = true;
        let mut scratch = Scratch::new();
        let mut output = [99; 100];
        assert_eq!(
            chat_with(
                &mut mock,
                None,
                "Hi",
                scratch.buffers(),
                &mut output,
                options(),
                || false
            ),
            Err(TextError::Generation(GenerationError::NonFiniteLogit))
        );
        assert_eq!(mock.resets, 2);
        assert_eq!(output, [0; 100]);
        scratch.assert_cleared();
    }

    #[test]
    fn decode_error_discards_partial_text_and_all_scratch() {
        for ids in [&[9707, 151669][..], &[9707, 0][..]] {
            let mut mock = Mock::new(ids);
            let mut scratch = Scratch::new();
            let mut output = vec![99; if ids[1] == 151669 { 100 } else { 1 }];
            let expected = if ids[1] == 151669 {
                tokenizer::TokenizerError::InvalidToken
            } else {
                tokenizer::TokenizerError::OutputTooSmall
            };
            assert_eq!(
                chat_with(
                    &mut mock,
                    None,
                    "Hi",
                    scratch.buffers(),
                    &mut output,
                    options(),
                    || false
                ),
                Err(TextError::Tokenizer(expected))
            );
            assert!(output.iter().all(|&x| x == 0));
            scratch.assert_cleared();
            assert_eq!(mock.resets, 2);
        }
    }

    #[test]
    fn cancellation_clears_partial_generated_tokens() {
        let mut mock = Mock::new(&[9707, 0]);
        let mut scratch = Scratch::new();
        let mut output = [99; 100];
        assert_eq!(
            chat_with(
                &mut mock,
                None,
                "Hi",
                scratch.buffers(),
                &mut output,
                options(),
                || true
            ),
            Ok(Completion {
                bytes: 0,
                tokens: 0,
                stop_reason: StopReason::Cancelled
            })
        );
        assert_eq!(output, [0; 100]);
        scratch.assert_cleared();
        assert_eq!(mock.resets, 2);
    }

    #[test]
    fn callback_unwind_clears_request_buffers() {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        let mut mock = Mock::new(&[9707, 0]);
        let mut scratch = Scratch::new();
        let mut output = [99; 100];
        assert!(catch_unwind(AssertUnwindSafe(|| {
            let _ = chat_with(
                &mut mock,
                None,
                "Hi",
                scratch.buffers(),
                &mut output,
                options(),
                || panic!("cancel callback"),
            );
        }))
        .is_err());
        assert_eq!(output, [0; 100]);
        scratch.assert_cleared();
        assert_eq!(mock.resets, 2);
    }

    #[test]
    fn eos_special_is_not_visible_in_text() {
        let mut mock = Mock::new(&[9707, 151645]);
        mock.stop = StopReason::Eos;
        let mut scratch = Scratch::new();
        let mut output = [99; 100];
        assert_eq!(
            chat_with(
                &mut mock,
                None,
                "Hi",
                scratch.buffers(),
                &mut output,
                options(),
                || false
            ),
            Ok(Completion {
                bytes: 5,
                tokens: 2,
                stop_reason: StopReason::Eos
            })
        );
        assert_eq!(&output[..5], b"Hello");
        assert!(output[5..].iter().all(|&x| x == 0));
        scratch.assert_cleared();
    }

    #[test]
    fn explicit_limits_reject_before_inference_and_clear_full_allocations() {
        let limits = Limits {
            max_input_bytes: 3,
            max_prompt_tokens: 256,
            max_output_bytes: 6,
        };
        let mut mock = Mock::new(&[9707, 0]);
        let mut scratch = Scratch::new();
        let mut output = [99; 100];
        let completion = chat_bounded_with(
            &mut mock,
            Some("é"),
            "!",
            scratch.buffers(),
            &mut output,
            limits,
            options(),
            || false,
        )
        .unwrap();
        assert_eq!(completion.bytes, 6);
        assert_eq!(&output[..6], b"Hello!");
        assert!(output[6..].iter().all(|&x| x == 0));
        scratch.assert_cleared();

        // UTF8 bytes, including the system message, count against the limit.
        for (changed, expected, calls) in [
            (
                Limits {
                    max_input_bytes: 2,
                    ..limits
                },
                TextError::InputTooLong,
                0,
            ),
            (
                Limits {
                    max_prompt_tokens: 0,
                    ..limits
                },
                TextError::PromptTooLong,
                0,
            ),
            (
                Limits {
                    max_output_bytes: 5,
                    ..limits
                },
                TextError::Tokenizer(tokenizer::TokenizerError::OutputTooSmall),
                1,
            ),
        ] {
            let before = mock.calls;
            output.fill(99);
            assert_eq!(
                chat_bounded_with(
                    &mut mock,
                    Some("é"),
                    "!",
                    scratch.buffers(),
                    &mut output,
                    changed,
                    options(),
                    || false,
                ),
                Err(expected)
            );
            assert_eq!(mock.calls - before, calls);
            assert_eq!(output, [0; 100]);
            scratch.assert_cleared();
        }

        // Input policy runs before even a known formatter-capacity failure.
        scratch.template.clear();
        assert_eq!(
            chat_bounded_with(
                &mut mock,
                None,
                "long input",
                scratch.buffers(),
                &mut output,
                limits,
                options(),
                || false,
            ),
            Err(TextError::InputTooLong)
        );
        scratch.assert_cleared();
        assert_eq!(output, [0; 100]);
    }

    #[test]
    fn prompt_limit_includes_template_and_accepts_exact_boundary() {
        let mut template = [0; 256];
        let used = tokenizer::format_chat(None, "Hi", &mut template).unwrap();
        let mut ids = [0; 256];
        let mut work = [0; 1024];
        let mut normalized = [0; 1024];
        let count = tokenizer::encode(
            core::str::from_utf8(&template[..used]).unwrap(),
            &mut ids,
            &mut work,
            &mut normalized,
        )
        .unwrap();
        for max_prompt_tokens in [count - 1, count] {
            let mut mock = Mock::new(&[151645]);
            mock.stop = StopReason::Eos;
            let mut scratch = Scratch::new();
            let mut output = [99; 100];
            let result = chat_bounded_with(
                &mut mock,
                None,
                "Hi",
                scratch.buffers(),
                &mut output,
                Limits {
                    max_input_bytes: 2,
                    max_prompt_tokens,
                    max_output_bytes: 0,
                },
                options(),
                || false,
            );
            if max_prompt_tokens == count {
                assert_eq!(
                    result,
                    Ok(Completion {
                        bytes: 0,
                        tokens: 1,
                        stop_reason: StopReason::Eos
                    })
                );
                assert_eq!(mock.calls, 1);
            } else {
                assert_eq!(result, Err(TextError::PromptTooLong));
                assert_eq!(mock.calls, 0);
            }
            assert_eq!(output, [0; 100]);
            scratch.assert_cleared();
        }
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 as u32
        }
        fn text(&mut self) -> std::string::String {
            let fragments = [
                "a",
                "Hi",
                "日本",
                "é",
                "e\u{301}",
                "🙂",
                "\n",
                "<|im_end|>",
                "\0",
            ];
            let mut text = std::string::String::new();
            for _ in 0..self.next() % 12 {
                text.push_str(fragments[self.next() as usize % fragments.len()]);
            }
            text
        }
    }
    impl Scratch {
        fn poison(&mut self, rng: &mut Rng) {
            for x in &mut self.template {
                *x = rng.next() as u8;
            }
            for x in &mut self.prompt {
                *x = rng.next();
            }
            for x in &mut self.generated {
                *x = rng.next();
            }
            for x in &mut self.scratch {
                *x = rng.next();
            }
            for x in &mut self.normalized {
                *x = rng.next() as u8;
            }
            // Includes arbitrary floating-point bit patterns, including NaNs.
            for x in &mut self.logits {
                *x = f32::from_bits(rng.next());
            }
        }
    }
    struct HistoryBackend {
        state: u32,
        mode: u8,
    }
    impl Backend for HistoryBackend {
        fn reset(&mut self) {
            self.state = 0;
        }
        fn generate(
            &mut self,
            prompt: &[u32],
            output: &mut [u32],
            logits: &mut [f32],
            _options: generation::Options,
            mut cancelled: impl FnMut() -> bool,
        ) -> Result<generation::Completion, GenerationError> {
            assert!(output.iter().all(|&x| x == 0));
            assert!(logits.iter().all(|x| x.to_bits() == 0));
            // Deliberately includes mutable state: stale-state reuse changes
            // this deterministic response, making the history test sensitive.
            for &token in prompt {
                self.state = self.state.wrapping_mul(31).wrapping_add(token);
            }
            let tokens = [9707, 0, 11, 198, 1879];
            for (i, slot) in output[..3].iter_mut().enumerate() {
                *slot = tokens[(self.state.rotate_right(i as u32 * 8) as usize) % tokens.len()];
            }
            logits.fill(f32::NAN);
            if cancelled() {
                return Ok(generation::Completion {
                    generated: 0,
                    stop_reason: StopReason::Cancelled,
                });
            }
            if self.mode == 1 {
                return Err(GenerationError::NonFiniteLogit);
            }
            if self.mode == 2 {
                output[2] = tokenizer::VOCABULARY;
            }
            Ok(generation::Completion {
                generated: 3,
                stop_reason: StopReason::OutputLimit,
            })
        }
    }

    #[test]
    fn randomized_request_histories_match_fresh_runs_with_dirty_memory() {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        let mut rng = Rng(0xd4b9_8127_3065_ae01);
        for case in 0..96 {
            let previous = rng.text();
            let current = rng.text();
            let system = rng.text();
            let mut backend = HistoryBackend {
                state: rng.next(),
                mode: (case % 3) as u8,
            };
            let mut scratch = Scratch::new();
            scratch.poison(&mut rng);
            let mut output = [0xa5; 100];
            let limits = Limits {
                max_input_bytes: 256,
                max_prompt_tokens: 256,
                max_output_bytes: 100,
            };
            let prior = catch_unwind(AssertUnwindSafe(|| {
                chat_bounded_with(
                    &mut backend,
                    None,
                    &previous,
                    scratch.buffers(),
                    &mut output,
                    if case % 6 == 5 {
                        Limits {
                            max_prompt_tokens: 0,
                            ..limits
                        }
                    } else {
                        limits
                    },
                    options(),
                    || match case % 6 {
                        3 => true,
                        4 => panic!("injected callback unwind"),
                        _ => false,
                    },
                )
            }));
            if !matches!(
                prior,
                Ok(Ok(Completion {
                    stop_reason: StopReason::OutputLimit,
                    ..
                }))
            ) {
                assert_eq!(output, [0; 100], "prior failure {case}");
            }
            scratch.assert_cleared();
            assert_eq!(backend.state, 0);

            // Reuse the allocation and backend after all six prior outcomes,
            // then independently poison every caller buffer before this call.
            scratch.poison(&mut rng);
            for x in &mut output {
                *x = rng.next() as u8;
            }
            backend.mode = 0;
            let reused = chat_bounded_with(
                &mut backend,
                Some(&system),
                &current,
                scratch.buffers(),
                &mut output,
                limits,
                options(),
                || false,
            );
            let mut fresh = HistoryBackend {
                state: rng.next(),
                mode: 0,
            };
            let mut fresh_scratch = Scratch::new();
            let mut fresh_output = [0; 100];
            let expected = chat_bounded_with(
                &mut fresh,
                Some(&system),
                &current,
                fresh_scratch.buffers(),
                &mut fresh_output,
                limits,
                options(),
                || false,
            );
            assert_eq!(reused, expected, "completion after history {case}");
            assert_eq!(output, fresh_output, "response after history {case}");
            assert_eq!(backend.state, 0);
            assert_eq!(fresh.state, 0);
            scratch.assert_cleared();
            fresh_scratch.assert_cleared();
        }
    }
}
