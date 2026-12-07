// Relate native selector decisions on successive physical decoder outputs to
// the production greedy sequence and authorized completion.
use crate::decoder_sequence::{call_at, prefix_replay, Call};
use crate::generation::{Completion, StopReason};
use crate::generation_verified as gv;
use crate::kernels;
use vstd::prelude::*;

verus! {

pub open spec fn history(prompt: Seq<u32>, emitted: Seq<u32>) -> Seq<u32> {
    prompt + emitted.drop_last()
}

pub open spec fn decision(prompt: Seq<u32>, emitted: Seq<u32>, calls: Seq<Call>, i: int) -> bool {
    kernels::is_first_max(calls[prompt.len() + i - 1].logits, emitted[i] as usize)
}

// The last emitted token is returned to the user without another decoder call.
pub proof fn selected_prefix(w: Seq<f32>, prompt: Seq<u32>, emitted: Seq<u32>, calls: Seq<Call>, n: nat)
    requires w.len() == 596049920, prompt.len() > 0, emitted.len() > 0, n <= emitted.len(),
        calls.len() == history(prompt,emitted).len() <= 2048,
        forall|i: int| 0 <= i < calls.len() ==> #[trigger] call_at(w,history(prompt,emitted),calls,i),
        forall|i: int| 0 <= i < n ==> #[trigger] decision(prompt,emitted,calls,i),
    ensures emitted.take(n as int) == gv::sequence(w,prompt,n),
    decreases n,
{
    if n == 0 {
        assert(emitted.take(0) =~= Seq::<u32>::empty());
        reveal_with_fuel(gv::sequence,1);
    } else {
        let i = n as int - 1;
        selected_prefix(w,prompt,emitted,calls,i as nat);
        let count = (prompt.len() + i) as nat;
        prefix_replay(w,history(prompt,emitted),calls,count);
        assert(history(prompt,emitted).take(count as int) =~= prompt + emitted.take(i));
        assert(decision(prompt,emitted,calls,i));
        gv::unique_choice(calls[count as int-1].logits,emitted[i] as usize);
        assert(emitted.take(n as int) =~= emitted.take(i).push(emitted[i]));
        reveal_with_fuel(gv::sequence,1);
    }
}

pub open spec fn public_output(emitted: Seq<u32>, extent: nat) -> Seq<u32> {
    emitted + Seq::new((extent-emitted.len()) as nat, |i: int| 0u32)
}

// buffers[0] is the cleared caller slice. Each successful selector overwrites
// precisely one word. All other words persist across polls and decoder calls.
pub open spec fn output_stores(emitted: Seq<u32>, buffers: Seq<Seq<u32>>, extent: nat) -> bool {
    &&& emitted.len() <= extent
    &&& buffers.len() == emitted.len() + 1
    &&& buffers[0] == Seq::new(extent, |i: int| 0u32)
    &&& forall|i: int| 0 <= i < emitted.len() ==> #[trigger] buffers[i+1] == buffers[i].update(i,emitted[i])
}

pub proof fn stored_prefix(emitted: Seq<u32>, buffers: Seq<Seq<u32>>, extent: nat, count: nat)
    requires output_stores(emitted,buffers,extent), count <= emitted.len(),
    ensures buffers[count as int] == public_output(emitted.take(count as int),extent),
    decreases count,
{
    if count == 0 {
        assert(buffers[0] =~= public_output(emitted.take(0),extent));
    } else {
        let i = count as int - 1;
        stored_prefix(emitted,buffers,extent,i as nat);
        assert(buffers[i+1] == buffers[i].update(i,emitted[i]));
        assert(buffers[i+1] =~= public_output(emitted.take(i+1),extent));
    }
}

// The machine writes completion.generated and then a byte discriminant.
// This predicate names those numerical fields before source-level decoding.
pub open spec fn reason(tag: u8) -> StopReason {
    if tag == 0 { StopReason::Eos } else if tag == 1 { StopReason::OutputLimit }
    else if tag == 2 { StopReason::ContextLimit } else { StopReason::Cancelled }
}

pub proof fn emitted_completion(w: Seq<f32>, prompt: Seq<u32>, emitted: Seq<u32>, calls: Seq<Call>,
    maximum: usize, capacity: int, extent: nat, generated: usize, tag: u8, buffers: Seq<Seq<u32>>)
    requires w.len() == 596049920, 0 < prompt.len() <= capacity <= 2048,
        0 < emitted.len() == generated <= maximum <= extent, generated <= capacity-prompt.len(),
        output_stores(emitted,buffers,extent),
        calls.len() == history(prompt,emitted).len(),
        forall|i: int| 0 <= i < calls.len() ==> #[trigger] call_at(w,history(prompt,emitted),calls,i),
        forall|i: int| 0 <= i < generated ==> #[trigger] decision(prompt,emitted,calls,i),
        forall|i: int| 0 <= i < generated-1 ==> !gv::eos(#[trigger] emitted[i]),
        gv::eos(emitted.last()) || generated == maximum || generated == capacity-prompt.len(),
        tag == if gv::eos(emitted.last()) {0u8} else if generated == maximum {1} else {2},
    ensures gv::authorized(w,prompt,maximum,capacity,buffers.last(),
        Completion{ generated, stop_reason: reason(tag) }),
{
    selected_prefix(w,prompt,emitted,calls,generated as nat);
    stored_prefix(emitted,buffers,extent,generated as nat);
    assert(emitted.take(generated as int) =~= emitted);
    assert(public_output(emitted,extent).take(generated as int) =~= emitted);
}

pub proof fn empty_completion(w: Seq<f32>, prompt: Seq<u32>, maximum: usize, capacity: int,
    extent: nat, cancelled: bool, tag: u8)
    requires 0 < prompt.len() <= capacity <= 2048, maximum <= extent,
        cancelled || maximum == 0 || prompt.len() == capacity,
        tag == if cancelled {3u8} else if maximum == 0 {1} else {2},
    ensures gv::authorized(w,prompt,maximum,capacity,public_output(Seq::empty(),extent),
        Completion{ generated: 0, stop_reason: reason(tag) }),
        cancelled ==> reason(tag) == StopReason::Cancelled,
        !cancelled && maximum == 0 ==> reason(tag) == StopReason::OutputLimit,
        !cancelled && maximum != 0 ==> reason(tag) == StopReason::ContextLimit,
{
    reveal_with_fuel(gv::sequence,1);
    assert(public_output(Seq::empty(),extent).take(0) =~= Seq::<u32>::empty());
}

} // verus!
