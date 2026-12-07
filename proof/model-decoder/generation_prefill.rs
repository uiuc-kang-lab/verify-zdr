// Glue the actual iterator's token reads to the successful decoder call contract.
use crate::decoder_cache::canonical_cache;
use crate::decoder_sequence::{Call, call_at, prefix_replay, raw_after};
use crate::generation_verified::{choice, replay, sequence, unique_choice};
use crate::kernels::is_first_max;
use vstd::prelude::*;

verus! {

// Covers an early poll cancellation: only the completed calls are required.
pub proof fn consumed_prefix(weights: Seq<f32>, prompt: Seq<u32>, read: Seq<u32>,
    calls: Seq<Call>, count: nat)
    requires weights.len() == 596049920, count <= prompt.len() <= 2048,
        read.len() == count, calls.len() == count,
        forall|i: int| 0 <= i < count ==> #[trigger] read[i] == prompt[i],
        forall|i: int| 0 <= i < count ==> #[trigger] call_at(weights,read,calls,i),
    ensures canonical_cache(raw_after(calls,count as int)) == replay(weights,prompt.take(count as int)).cache,
        raw_after(calls,count as int).len() == count * 57344,
        count > 0 ==> calls[count as int-1].logits == replay(weights,prompt.take(count as int)).logits,
        forall|old: int, j: int| 0 <= old <= count && 0 <= j < raw_after(calls,old).len() ==>
            #[trigger] raw_after(calls,count as int)[j] == #[trigger] raw_after(calls,old)[j],
{
    assert(read =~= prompt.take(count as int));
    prefix_replay(weights,read,calls,count);
    assert(read.take(count as int) =~= read);
}

// The linked finite selector supplies is_first_max on the *last* physical output.
pub proof fn first_emission(weights: Seq<f32>, prompt: Seq<u32>, read: Seq<u32>,
    calls: Seq<Call>, best: usize)
    requires weights.len() == 596049920, 0 < prompt.len() < 2048,
        calls.len() == prompt.len(), read.len() == prompt.len(),
        forall|i: int| 0 <= i < read.len() ==> #[trigger] read[i] == prompt[i],
        forall|i: int| 0 <= i < calls.len() ==> #[trigger] call_at(weights,read,calls,i),
        is_first_max(calls.last().logits,best),
    ensures best < 151936,
        best == choice(replay(weights,prompt).logits),
        sequence(weights,prompt,1) == seq![best as u32],
{
    consumed_prefix(weights,prompt,read,calls,prompt.len());
    assert(prompt.take(prompt.len() as int) =~= prompt);
    assert(read =~= prompt);
    prefix_replay(weights,read,calls,prompt.len());
    unique_choice(calls.last().logits,best);
    reveal_with_fuel(sequence,2);
    assert(prompt + Seq::<u32>::empty() =~= prompt);
}

} // verus!
