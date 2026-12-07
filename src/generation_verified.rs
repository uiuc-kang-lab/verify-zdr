//! Production greedy generation: actual decoder calls and selected output.
//! Native floating-point semantics and the caller-supplied cancellation callback
//! remain explicit premises. The callback can suppress output, never select it.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use crate::decoder::Decoder;
use crate::generation::{Completion, GenerationError, Options, StopReason};
use crate::qwen3::VOCAB;
#[cfg(verus_keep_ghost)]
use crate::{decoder_model as dm, decoder_cache::canonical_cache, kernels};

verus! {

pub struct State { pub cache: Seq<u32>, pub logits: Seq<f32> }

#[verifier::opaque]
pub open spec fn replay(weights: Seq<f32>, tokens: Seq<u32>) -> State
    decreases tokens.len(),
{
    if tokens.len() == 0 {
        State { cache: Seq::empty(), logits: Seq::new(VOCAB as nat, |i:int| 0.0f32) }
    } else {
        let previous = replay(weights, tokens.drop_last());
        State {
            cache: dm::layers(weights, tokens.last() as int, previous.cache, tokens.len() - 1, 28).cache,
            logits: dm::logits(weights, tokens.last() as int, previous.cache, tokens.len() - 1),
        }
    }
}

pub open spec fn choice(scores: Seq<f32>) -> usize {
    if exists|best: usize| kernels::is_first_max(scores, best) {
        choose|best: usize| kernels::is_first_max(scores, best)
    } else { 0usize }
}

pub proof fn unique_choice(scores: Seq<f32>, best: usize)
    requires kernels::is_first_max(scores, best),
    ensures choice(scores) == best,
{
    let other = choice(scores);
    assert(kernels::is_first_max(scores, other));
    if other < best {
        assert(kernels::score_key(scores[other as int].to_bits_spec())
            < kernels::score_key(scores[best as int].to_bits_spec()));
    } else if best < other {
        assert(kernels::score_key(scores[best as int].to_bits_spec())
            < kernels::score_key(scores[other as int].to_bits_spec()));
    }
}

#[verifier::opaque]
pub open spec fn sequence(weights: Seq<f32>, prompt: Seq<u32>, count: nat) -> Seq<u32>
    decreases count,
{
    if count == 0 { Seq::empty() }
    else {
        let prefix = sequence(weights, prompt, (count - 1) as nat);
        prefix.push(choice(replay(weights, prompt + prefix).logits) as u32)
    }
}

pub open spec fn finite_scores(scores:Seq<f32>)->bool {
    forall|j:int| 0<=j<scores.len() ==> (#[trigger] scores[j].to_bits_spec() & 0x7fff_ffffu32)<0x7f80_0000u32
}

pub open spec fn finite_choice(weights:Seq<f32>,prompt:Seq<u32>,i:nat)->bool {
    finite_scores(replay(weights,prompt+sequence(weights,prompt,i)).logits)
}

pub open spec fn checked_choices(weights:Seq<f32>,prompt:Seq<u32>,count:nat)->bool {
    forall|i:nat| i<count ==> #[trigger] finite_choice(weights,prompt,i)
}

pub open spec fn eos(token:u32) -> bool { token == 151643 || token == 151645 }

pub open spec fn bad_choice(weights:Seq<f32>,prompt:Seq<u32>,i:nat)->bool {
    let prefix=sequence(weights,prompt,i);
    !finite_choice(weights,prompt,i) && (forall|j:int| 0<=j<i ==> !eos(#[trigger] prefix[j]))
}

pub open spec fn valid_buffers(prompt:Seq<u32>,limit:int,budget:usize,output_len:nat,logits_len:nat)->bool {
    &&& 0<prompt.len()<=limit
    &&& forall|j:int| 0<=j<prompt.len() ==> #[trigger] prompt[j]<VOCAB
    &&& budget<=output_len && logits_len==VOCAB
}

pub open spec fn numerical_failure(weights:Seq<f32>,prompt:Seq<u32>,budget:usize)->bool {
    exists|i:nat| i<budget && #[trigger] bad_choice(weights,prompt,i)
}

pub open spec fn authorized(weights:Seq<f32>, prompt:Seq<u32>, maximum:usize, capacity:int,
    output:Seq<u32>, completion:Completion) -> bool {
    &&& completion.generated <= maximum
    &&& completion.generated <= output.len()
    &&& output.take(completion.generated as int) == sequence(weights,prompt,completion.generated as nat)
    &&& forall|j:int| completion.generated <= j < output.len() ==> #[trigger] output[j] == 0
    &&& match completion.stop_reason {
        StopReason::Cancelled => completion.generated == 0,
        _ => prompt.len() > 0 && prompt.len() <= capacity
            && completion.generated <= capacity - prompt.len()
            && (completion.generated == 0 ==> maximum == 0 || prompt.len() == capacity)
            && (completion.generated > 0 ==>
                (eos(output[completion.generated as int - 1])
                || completion.generated == maximum || completion.generated == capacity - prompt.len())
                && forall|j:int| 0 <= j < completion.generated - 1 ==> !eos(#[trigger] output[j]))
            // Match the executable priority: EOS, then output budget, then
            // context capacity. A zero output budget also wins at full context.
            && match completion.stop_reason {
                StopReason::Eos => completion.generated > 0
                    && eos(output[completion.generated as int - 1]),
                StopReason::OutputLimit => completion.generated == maximum
                    && (completion.generated > 0 ==> !eos(output[completion.generated as int - 1])),
                StopReason::ContextLimit => completion.generated == capacity - prompt.len()
                    && completion.generated < maximum
                    && (completion.generated > 0 ==> !eos(output[completion.generated as int - 1])),
                StopReason::Cancelled => false,
            },
    }
}

pub fn clear(words: &mut [u32])
    ensures final(words).len() == old(words).len(),
        forall|i:int| 0 <= i < final(words).len() ==> #[trigger] final(words)@[i] == 0,
{
    let mut i=0;
    while i < words.len()
        invariant i <= words.len(), words.len() == old(words).len(),
            forall|j:int| 0 <= j < i ==> #[trigger] words@[j] == 0,
        decreases words.len()-i,
    { words[i]=0; i+=1; }
}

pub fn first_max(scores:&[f32]) -> (result:Result<u32,GenerationError>)
    requires scores.len() == VOCAB,
    ensures match result { Ok(token) => token < VOCAB && token == choice(scores@) && finite_scores(scores@),
        Err(e) => e==GenerationError::NonFiniteLogit && !finite_scores(scores@) },
{
    let mut i=0;
    while i < scores.len()
        invariant i <= scores.len(), scores.len()==VOCAB,
            forall|j:int| 0 <= j < i ==> (#[trigger] scores@[j].to_bits_spec() & 0x7fff_ffffu32)<0x7f80_0000u32,
            forall|j:int| 0 <= j < i ==> !kernels::nan_bits(scores@[j].to_bits_spec()),
        decreases scores.len()-i,
    {
        let bits=scores[i].to_bits();
        if (bits & 0x7fff_ffffu32) >= 0x7f80_0000u32 {
            proof {assert(!finite_scores(scores@)) by {assert(scores@[i as int].to_bits_spec()==bits);}}
            return Err(GenerationError::NonFiniteLogit);
        }
        i+=1;
    }
    match crate::kernels::argmax(scores) {
        Ok(best) => { proof { unique_choice(scores@,best); } Ok(best as u32) },
        Err(_) => Err(GenerationError::NonFiniteLogit),
    }
}

pub fn generate<F: FnMut() -> bool>(decoder:&mut Decoder, prompt:&[u32], output:&mut[u32],
    logits:&mut[f32], options:Options, mut cancelled:F) -> (result:Result<Completion,GenerationError>)
    requires crate::native_float::native_model(), old(decoder).valid(),
        forall|f:F| f.requires(()),
    ensures final(decoder).valid(), final(decoder).position()==0,
        final(decoder).written().len()==0,
        final(decoder).model_weights()==old(decoder).model_weights(),
        final(decoder).limit()==old(decoder).limit(),
        final(output).len()==old(output).len(), final(logits).len()==old(logits).len(),
        forall|i:int| 0 <= i < final(logits).len() ==> f32_to_bits(#[trigger] final(logits)@[i])==0,
        match result {
            Ok(completion) => authorized(old(decoder).model_weights(),prompt@,options.max_new_tokens,
                old(decoder).limit(),final(output)@,completion)
                && checked_choices(old(decoder).model_weights(),prompt@,completion.generated as nat),
            Err(e) => (valid_buffers(prompt@,old(decoder).limit(),options.max_new_tokens,old(output).len() as nat,old(logits).len() as nat) ==> e==GenerationError::NonFiniteLogit)
                && (forall|i:int| 0 <= i < final(output).len() ==> #[trigger] final(output)@[i]==0)
                && (e==GenerationError::NonFiniteLogit ==> numerical_failure(old(decoder).model_weights(),prompt@,options.max_new_tokens)),
        },
{
    proof { reveal(sequence); }
    decoder.reset();
    clear(output);
    crate::reset(logits);
    let result=run(decoder,prompt,output,logits,options,&mut cancelled);
    match &result {
        Ok(completion) => { if let StopReason::Cancelled = completion.stop_reason {
            clear(output);
            proof { reveal(sequence); assert(output@.take(0) =~= Seq::<u32>::empty()); }
        } },
        Err(_) => clear(output),
    }
    decoder.reset();
    crate::reset(logits);
    result
}

fn run<F: FnMut()->bool>(decoder:&mut Decoder,prompt:&[u32],output:&mut[u32],logits:&mut[f32],
    options:Options,cancelled:&mut F) -> (result:Result<Completion,GenerationError>)
    requires crate::native_float::native_model(),old(decoder).valid(),old(decoder).position()==0,
        old(decoder).written().len()==0, forall|f:F| f.requires(()),
        forall|i:int| 0<=i<old(output).len() ==> #[trigger] old(output)@[i]==0,
    ensures final(decoder).valid(),final(decoder).model_weights()==old(decoder).model_weights(),
        final(decoder).limit()==old(decoder).limit(),final(output).len()==old(output).len(),
        final(logits).len()==old(logits).len(),
        match result { Ok(c) => checked_choices(old(decoder).model_weights(),prompt@,c.generated as nat)
            && (c.stop_reason == StopReason::Cancelled && c.generated==0
            || authorized(old(decoder).model_weights(),prompt@,options.max_new_tokens,old(decoder).limit(),final(output)@,c)),
            Err(e) => (valid_buffers(prompt@,old(decoder).limit(),options.max_new_tokens,old(output).len() as nat,old(logits).len() as nat) ==> e==GenerationError::NonFiniteLogit)
                && (e==GenerationError::NonFiniteLogit ==> numerical_failure(old(decoder).model_weights(),prompt@,options.max_new_tokens)) },
{
    let capacity=decoder.capacity();
    if prompt.len()==0 { return Err(GenerationError::EmptyPrompt); }
    if prompt.len()>capacity { return Err(GenerationError::PromptTooLong); }
    let mut p=0;
    while p<prompt.len()
        invariant p<=prompt.len(), decoder.valid(),decoder.position()==0,decoder.written().len()==0,
            decoder.model_weights()==old(decoder).model_weights(),decoder.limit()==old(decoder).limit(),
            output@==old(output)@, logits@==old(logits)@,
            forall|i:int| 0<=i<output.len() ==> #[trigger] output@[i]==0,
            0<prompt.len()<=capacity,capacity==old(decoder).limit(),
            forall|i:int| 0<=i<p ==> #[trigger] prompt@[i]<VOCAB,
        decreases prompt.len()-p,
    { if prompt[p] as usize >= VOCAB { return Err(GenerationError::InvalidToken); } p+=1; }
    if output.len()<options.max_new_tokens { return Err(GenerationError::OutputBuffer); }
    if logits.len()!=VOCAB { return Err(GenerationError::LogitsBuffer); }
    proof { reveal(sequence); assert(output@.take(0) =~= Seq::<u32>::empty()); }
    if cancelled() { return Ok(Completion { generated:0,stop_reason:StopReason::Cancelled }); }
    if options.max_new_tokens==0 { return Ok(Completion { generated:0,stop_reason:StopReason::OutputLimit }); }
    if prompt.len()==capacity { return Ok(Completion { generated:0,stop_reason:StopReason::ContextLimit }); }
    let ghost weights=decoder.model_weights();
    proof { reveal(replay); assert(canonical_cache(decoder.written()) =~= Seq::<u32>::empty()); }
    let mut p=0;
    while p<prompt.len()
        invariant crate::native_float::native_model(), decoder.valid(),decoder.model_weights()==weights,
            decoder.limit()==capacity,decoder.position()==p,p<=prompt.len()<capacity,
            weights==old(decoder).model_weights(),capacity==old(decoder).limit(),
            output@==old(output)@,old(logits).len()==VOCAB,
            logits.len()==VOCAB, forall|i:int| 0<=i<prompt.len() ==> #[trigger] prompt@[i]<VOCAB,
            canonical_cache(decoder.written())==replay(weights,prompt@.take(p as int)).cache,
            p>0 ==> logits@==replay(weights,prompt@.take(p as int)).logits,
            forall|f:F| f.requires(()),
        decreases prompt.len()-p,
    {
        if cancelled() { return Ok(Completion { generated:0,stop_reason:StopReason::Cancelled }); }
        let r=decoder.step(prompt[p] as usize,logits);
        proof {
            assert(prompt@.take(p as int+1).drop_last() =~= prompt@.take(p as int));
            assert(prompt@.take(p as int+1).last()==prompt@[p as int]);
            reveal(replay);
        }
        p+=1;
    }
    proof { assert(prompt@.take(prompt.len() as int) =~= prompt@); reveal(sequence); }
    let mut generated=0usize;
    loop
        invariant crate::native_float::native_model(),decoder.valid(),decoder.model_weights()==weights,
            decoder.limit()==capacity,0<prompt.len()<capacity,
            weights==old(decoder).model_weights(),capacity==old(decoder).limit(),old(logits).len()==VOCAB,
            decoder.position()==prompt.len()+generated,logits.len()==VOCAB,
            output.len()==old(output).len(),options.max_new_tokens<=output.len(),
            checked_choices(weights,prompt@,generated as nat),
            generated<options.max_new_tokens,generated<capacity-prompt.len(),
            output@.take(generated as int)==sequence(weights,prompt@,generated as nat),
            forall|i:int| generated<=i<output.len() ==> #[trigger] output@[i]==0,
            forall|i:int| 0<=i<generated ==> !eos(#[trigger] output@[i]),
            canonical_cache(decoder.written())==replay(weights,prompt@+sequence(weights,prompt@,generated as nat)).cache,
            logits@==replay(weights,prompt@+sequence(weights,prompt@,generated as nat)).logits,
            forall|f:F| f.requires(()),
        decreases options.max_new_tokens-generated,
    {
        if cancelled() { return Ok(Completion { generated:0,stop_reason:StopReason::Cancelled }); }
        let token=match first_max(logits) {
            Ok(t)=>t,
            Err(e)=>{
                proof {
                    let prefix=sequence(weights,prompt@,generated as nat);
                    assert forall|j:int| 0<=j<generated implies !eos(#[trigger] prefix[j]) by {
                        assert(prefix[j]==output@[j]);
                    }
                    assert(bad_choice(weights,prompt@,generated as nat));
                }
                return Err(e);
            },
        };
        let ghost prefix=sequence(weights,prompt@,generated as nat);
        proof {
            assert(finite_choice(weights,prompt@,generated as nat));
            assert forall|i:nat| i<generated+1 implies #[trigger] finite_choice(weights,prompt@,i) by {
                if i<generated { assert(finite_choice(weights,prompt@,i)); }
            }
        }
        output[generated]=token;
        proof {
            reveal(sequence);
            assert(output@.take(generated as int+1) =~= prefix.push(token));
        }
        generated+=1;
        if token==151643 || token==151645 { return Ok(Completion { generated,stop_reason:StopReason::Eos }); }
        if generated==options.max_new_tokens { return Ok(Completion { generated,stop_reason:StopReason::OutputLimit }); }
        if generated==capacity-prompt.len() { return Ok(Completion { generated,stop_reason:StopReason::ContextLimit }); }
        if cancelled() { return Ok(Completion { generated:0,stop_reason:StopReason::Cancelled }); }
        let r=decoder.step(token as usize,logits);
        proof {
            assert((prompt@+prefix.push(token)).drop_last() =~= prompt@+prefix);
            assert((prompt@+prefix.push(token)).last()==token);
            reveal(replay);
        }
    }
}

/// Every greedy prefix is stable when the public generation budget increases.
pub proof fn sequence_prefix(weights:Seq<f32>,prompt:Seq<u32>,short:nat,long:nat)
    requires short<=long,
    ensures sequence(weights,prompt,long).len()==long,
        sequence(weights,prompt,long).take(short as int)==sequence(weights,prompt,short),
    decreases long,
{
    reveal(sequence);
    if long>0 {
        sequence_prefix(weights,prompt,(long-1) as nat,(long-1) as nat);
        if short<long { sequence_prefix(weights,prompt,short,(long-1) as nat); }
        assert(sequence(weights,prompt,long).take(short as int) =~= sequence(weights,prompt,short));
    }
}

/// A complete successful generation has a unique released token sequence.
/// Old decoder/cache/scratch/output contents are absent from the premises.
pub proof fn success_unique(weights:Seq<f32>,prompt:Seq<u32>,maximum:usize,capacity:int,
    left:Seq<u32>,right:Seq<u32>,lc:Completion,rc:Completion)
    requires authorized(weights,prompt,maximum,capacity,left,lc),
        authorized(weights,prompt,maximum,capacity,right,rc),left.len()==right.len(),
        lc.stop_reason != StopReason::Cancelled, rc.stop_reason != StopReason::Cancelled,
    ensures lc.generated==rc.generated,left==right,
{
    if lc.generated<rc.generated {
        assert(lc.generated>0);
        sequence_prefix(weights,prompt,lc.generated as nat,rc.generated as nat);
        let n=lc.generated as int;
        let m=rc.generated as int;
        assert(right.take(m).take(n) =~= right.take(n));
        assert(left.take(n)==right.take(n));
        assert(left.take(n)[n-1]==left[n-1]);
        assert(right.take(n)[n-1]==right[n-1]);
        assert(left[n-1]==right[n-1]);
        assert(eos(left[lc.generated as int-1]));
        assert(!eos(right[lc.generated as int-1]));
    } else if rc.generated<lc.generated {
        assert(rc.generated>0);
        sequence_prefix(weights,prompt,rc.generated as nat,lc.generated as nat);
        let n=rc.generated as int;
        let m=lc.generated as int;
        assert(left.take(m).take(n) =~= left.take(n));
        assert(left.take(n)==right.take(n));
        assert(left.take(n)[n-1]==left[n-1]);
        assert(right.take(n)[n-1]==right[n-1]);
        assert(left[n-1]==right[n-1]);
        assert(eos(right[rc.generated as int-1]));
        assert(!eos(left[rc.generated as int-1]));
    }
    assert forall|i:int| 0<=i<left.len() implies #[trigger] left[i]==right[i] by {
        if i<lc.generated {
            assert(left.take(lc.generated as int)[i]==left[i]);
            assert(right.take(rc.generated as int)[i]==right[i]);
        }
    }
    assert(left =~= right);
}
} // verus!

#[cfg(test)]
mod tests {
    extern crate std;
    use super::{first_max, GenerationError, VOCAB};
    use std::vec;

    #[test]
    fn production_selector_uses_finite_max_and_first_tie() {
        let mut logits = vec![f32::MIN; VOCAB];
        logits[9] = 7.0;
        logits[1024] = 7.0;
        logits[VOCAB - 1] = 7.0;
        assert_eq!(first_max(&logits), Ok(9));
        logits[VOCAB - 1] = f32::MAX;
        assert_eq!(first_max(&logits), Ok((VOCAB - 1) as u32));
    }

    #[test]
    fn production_selector_ties_signed_zeros_and_orders_subnormals() {
        let mut logits = vec![-1.0; VOCAB];
        logits[23] = -0.0;
        logits[24] = 0.0;
        assert_eq!(first_max(&logits), Ok(23));
        logits[25] = f32::from_bits(1);
        assert_eq!(first_max(&logits), Ok(25));
        logits[25] = f32::from_bits(0x8000_0001);
        assert_eq!(first_max(&logits), Ok(23));
    }

    #[test]
    fn production_selector_rejects_nonfinite_values_at_the_last_index() {
        let mut logits = vec![0.0; VOCAB];
        logits[0] = f32::MAX;
        for bits in [0x7f80_0000, 0xff80_0000, 0x7fc0_0000, 0xffc0_0000,
                     0x7f80_0001, 0xff80_0001, 0x7fff_ffff, 0xffff_ffff] {
            logits[VOCAB - 1] = f32::from_bits(bits);
            assert_eq!(first_max(&logits), Err(GenerationError::NonFiniteLogit));
        }
    }
}
