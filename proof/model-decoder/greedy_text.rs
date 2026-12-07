// Decode the physically selected greedy prefix at the public byte limit.
use crate::generation::{Completion,StopReason};
use crate::generation_verified::{authorized,sequence};
use crate::text_decode_folds::{accepted_text, finish_record, next_token, Prefix};
use crate::tokenizer::verified_decode::decode_model;
use vstd::prelude::*;

verus! {

pub proof fn greedy_bytes(weights: Seq<f32>, prompt: Seq<u32>, budget: usize, context: int,
    generated: Seq<u32>, completion: Completion, physical: nat, byte_limit: nat, states: Seq<Prefix>)
    requires
        authorized(weights,prompt,budget,context,generated,completion),
        completion.stop_reason != StopReason::Cancelled,
        states.len() == completion.generated + 1,
        states[0] == Ok((Seq::<u8>::empty(),Seq::<u8>::empty())),
        forall|i: int| 0 <= i < completion.generated ==> #[trigger] states[i+1] ==
            next_token(states[i],generated[i],if byte_limit < physical {byte_limit} else {physical}),
    ensures
        finish_record(states.last(),if byte_limit < physical {byte_limit} else {physical})
        == decode_model(sequence(weights,prompt,completion.generated as nat),true,
                        if byte_limit < physical {byte_limit} else {physical}),
{
    accepted_text(generated,completion.generated as nat,byte_limit,physical,states);
}

} // verus!
