//! Fixed-work token selection for the V3 two-token decode schedule.
use vstd::prelude::*;
use crate::embedding::select;
use crate::{decoder::Decoder, qwen3::VOCAB, v3_prompt::PREFILL_SLOTS};
#[cfg(verus_keep_ghost)]
use crate::{decoder_cache::canonical_cache, generation_verified::{choice,replay,unique_choice}};
#[cfg(verus_keep_ghost)]
use crate::kernels;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

verus! {
fn ordering_key(bits: u32) -> (key: u32)
    ensures key == kernels::score_key(bits),
{
    let signed = select(bits >= 0x8000_0000, bits | 0x8000_0000, !bits);
    select(bits == 0x8000_0000, signed, 0x8000_0000)
}

pub open spec fn finite(bits: u32) -> bool {
    (bits & 0x7fff_ffffu32) < 0x7f80_0000u32
}

/// Scan the entire public vocabulary even on nonfinite input. Return a
/// private validity bit so dummy steps can discard their predicted token.
pub fn predict(scores: &[f32]) -> (result: (u32, bool))
    requires 0 < scores.len() <= u32::MAX,
    ensures result.0 < scores.len(),
        result.1 == (forall|j:int| 0 <= j < scores.len() ==> finite(#[trigger] scores@[j].to_bits_spec())),
        result.1 ==> kernels::is_first_max(scores@, result.0 as usize),
{
    let bits = scores[0].to_bits();
    let mut valid = (bits & 0x7fff_ffff) < 0x7f80_0000;
    let mut best = 0u32;
    let mut key = ordering_key(bits);
    let mut i = 1usize;
    while i < scores.len()
        invariant 1 <= i <= scores.len() <= u32::MAX, best < i,
            key == kernels::score_key(scores@[best as int].to_bits_spec()),
            valid == (forall|j:int| 0 <= j < i ==> finite(#[trigger] scores@[j].to_bits_spec())),
            forall|j:int| 0 <= j < i ==> kernels::score_key(#[trigger] scores@[j].to_bits_spec()) <= key,
            forall|j:int| 0 <= j < best ==> kernels::score_key(#[trigger] scores@[j].to_bits_spec()) < key,
        decreases scores.len() - i,
    {
        let bits = scores[i].to_bits();
        valid = valid & ((bits & 0x7fff_ffff) < 0x7f80_0000);
        let current = ordering_key(bits);
        let replace = current > key;
        best = select(replace, best, i as u32);
        key = select(replace, key, current);
        i += 1;
    }
    (best, valid)
}

pub struct Reply {
    pub first: u32,
    pub second: u32,
    pub count: u32,
    pub valid: bool,
}

pub open spec fn all_finite(scores: Seq<f32>) -> bool {
    forall|j:int| 0 <= j < scores.len() ==> finite(#[trigger] scores[j].to_bits_spec())
}

// The real prefix uses reference positions 0..used. The first generated
// token goes into the slot immediately following the prompt. All later
// decoder steps are private dummy work and cannot affect the saved answer.
pub fn generate(decoder: &mut Decoder, ids: &[u32; PREFILL_SLOTS], used: usize,
    logits: &mut [f32]) -> (reply: Reply)
    requires crate::native_float::native_model(), old(decoder).valid(),
        old(decoder).limit() >= PREFILL_SLOTS + 2, old(logits).len() == VOCAB,
        0 < used <= PREFILL_SLOTS,
        forall|j:int| 0 <= j < used ==> #[trigger] ids@[j] < VOCAB,
    ensures final(decoder).valid(), final(decoder).position() == 0, final(decoder).written().len() == 0,
        final(decoder).model_weights() == old(decoder).model_weights(), final(decoder).limit() == old(decoder).limit(),
        final(logits).len() == VOCAB,
        forall|j:int| 0 <= j < VOCAB ==> f32_to_bits(#[trigger] final(logits)@[j]) == 0,
        ({
            let w = old(decoder).model_weights();
            let prompt = ids@.take(used as int);
            let scores = replay(w,prompt).logits;
            let a = choice(scores) as u32;
            let eos = a == 151643 || a == 151645;
            let next = replay(w,prompt.push(a)).logits;
            &&& reply.valid == (all_finite(scores) && (eos || all_finite(next)))
            &&& reply.valid ==> reply.first == a && reply.count == (if eos { 1u32 } else { 2u32 })
                && reply.second == (if eos { 0u32 } else { choice(next) as u32 })
            &&& !reply.valid ==> reply.count == 0 && reply.first == 0 && reply.second == 0
        }),
{
    decoder.reset();
    let ghost w = decoder.model_weights();
    let ghost prompt = ids@.take(used as int);
    let ghost expected = replay(w,prompt).logits;
    let ghost a = choice(expected) as u32;
    let ghost next = replay(w,prompt.push(a)).logits;
    let mut first = 0u32;
    let mut second = 0u32;
    let mut first_ok = false;
    let mut second_ok = false;
    let mut i = 0usize;
    proof { reveal(replay); assert(canonical_cache(decoder.written()) =~= Seq::<u32>::empty()); }
    while i < PREFILL_SLOTS + 1
        invariant
            0 < used <= PREFILL_SLOTS, i <= PREFILL_SLOTS + 1,
            prompt == ids@.take(used as int), prompt.len() == used,
            expected == replay(w,prompt).logits, a == choice(expected) as u32,
            next == replay(w,prompt.push(a)).logits,
            forall|j:int| 0 <= j < used ==> #[trigger] ids@[j] < VOCAB,
            crate::native_float::native_model(), decoder.valid(), decoder.position() == i,
            decoder.model_weights() == w, w == old(decoder).model_weights(),
            decoder.limit() == old(decoder).limit() >= PREFILL_SLOTS + 2,
            logits.len() == VOCAB, first < VOCAB, second < VOCAB,
            i <= used ==> canonical_cache(decoder.written()) == replay(w,prompt.take(i as int)).cache,
            i < used ==> !first_ok, i <= used ==> !second_ok,
            i >= used ==> first_ok == all_finite(expected) && (first_ok ==> first == a),
            i > used && first_ok && first != 151643 && first != 151645 ==>
                second_ok == all_finite(next) && (second_ok ==> second == choice(next)),
        decreases PREFILL_SLOTS + 1 - i,
    {
        // The only indexed prompt load is selected by the public round.
        let raw = if i < PREFILL_SLOTS { ids[i] } else { 0 };
        let continue_first = first_ok & (first != 151643) & (first != 151645);
        let feedback = select((i == used) & continue_first, 0, first);
        let token = select(i < used, feedback, raw);
        let _ = decoder.step(token as usize, logits);
        let (prediction, ok) = predict(logits);
        proof {
            if ok { unique_choice(logits@, prediction as usize); }
            if i < used {
                assert(prompt.take(i as int+1).drop_last() =~= prompt.take(i as int));
                assert(prompt.take(i as int+1).last() == raw);
                if i+1 == used { assert(prompt.take(i as int+1) =~= prompt); }
                reveal(replay);
                if i+1 == used { assert(logits@ == expected); }
            } else if i == used && continue_first {
                assert(prompt.take(i as int) =~= prompt);
                assert(prompt.push(a).drop_last() =~= prompt);
                reveal(replay);
                assert(logits@ == next);
            }
        }
        first = select(i+1 == used, first, prediction);
        second = select((i == used) & continue_first, second, prediction);
        first_ok = first_ok | ((i+1 == used) & ok);
        second_ok = second_ok | ((i == used) & continue_first & ok);
        i += 1;
    }
    let eos = (first == 151643) | (first == 151645);
    let valid = first_ok & (eos | second_ok);
    decoder.reset();
    crate::reset(logits);
    Reply {
        first: select(valid, 0, first),
        second: select(valid & !eos, 0, second),
        count: select(valid, 0, select(eos, 2, 1)),
        valid,
    }
}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_scan_agrees_on_ties_and_rejects_all_nonfinite_positions() {
        let scores = [-3.0, -0.0, 0.0, -1.0];
        assert_eq!(predict(&scores), (1, true));
        for i in 0..scores.len() {
            for bad in [f32::INFINITY, f32::NEG_INFINITY, f32::from_bits(0x7fc0_0123)] {
                let mut trial = scores;
                trial[i] = bad;
                assert!(!predict(&trial).1);
            }
        }
        assert_eq!(predict(&[1.0, 5.0, 5.0, 0.0]), (1, true));
    }
}
