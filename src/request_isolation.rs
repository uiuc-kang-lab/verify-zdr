//! Verified request-reset and two-run storage isolation building blocks.
//!
//! The storage replay theorem holds for the same operation/write trace
//! over unrelated previous backing contents. It does not prove that the Qwen
//! transformer, tokenizer, or cancellation callback produces that same trace.
use vstd::prelude::*;
use crate::layered_cache::LayeredCache;
use crate::session::Session;

verus! {

pub open spec fn zero_bits(words: Seq<f32>) -> bool {
    forall|i: int| 0 <= i < words.len() ==> f32_to_bits(#[trigger] words[i]) == 0u32
}

/// Reset the actual decoder's cache and ten activation buffers. The caller must
/// supply every live mutable activation buffer; this does not erase registers
/// or copies outside these arguments, and does not prove subsequent inference.
pub fn reset_decoder_state(
    cache: &mut LayeredCache<'_>,
    x: &mut [f32], norm: &mut [f32], q: &mut [f32], k: &mut [f32], v: &mut [f32],
    attention: &mut [f32], projected: &mut [f32], gate: &mut [f32],
    up: &mut [f32], scores: &mut [f32],
)
    requires old(cache).valid(),
    ensures
        final(cache).valid(), final(cache).is_active(), final(cache).cleared(),
        final(cache).written().len() == 0,
        final(cache).completed_positions() == 0, final(cache).pending_layer() == 0,
        final(cache).layer_count() == old(cache).layer_count(),
        final(cache).position_capacity() == old(cache).position_capacity(),
        final(cache).record_words() == old(cache).record_words(),
        zero_bits(final(x)@), final(x)@.len() == old(x)@.len(),
        zero_bits(final(norm)@), final(norm)@.len() == old(norm)@.len(),
        zero_bits(final(q)@), final(q)@.len() == old(q)@.len(),
        zero_bits(final(k)@), final(k)@.len() == old(k)@.len(),
        zero_bits(final(v)@), final(v)@.len() == old(v)@.len(),
        zero_bits(final(attention)@), final(attention)@.len() == old(attention)@.len(),
        zero_bits(final(projected)@), final(projected)@.len() == old(projected)@.len(),
        zero_bits(final(gate)@), final(gate)@.len() == old(gate)@.len(),
        zero_bits(final(up)@), final(up)@.len() == old(up)@.len(),
        zero_bits(final(scores)@), final(scores)@.len() == old(scores)@.len(),
{
    cache.finish();
    cache.begin();
    crate::reset(x);
    crate::reset(norm);
    crate::reset(q);
    crate::reset(k);
    crate::reset(v);
    crate::reset(attention);
    crate::reset(projected);
    crate::reset(gate);
    crate::reset(up);
    crate::reset(scores);
}

/// Representation relation that deliberately ignores uninitialized backing.
pub open spec fn related_sessions(left: &Session<'_>, right: &Session<'_>) -> bool {
    left.valid() && right.valid()
        && left.contents().len() == right.contents().len()
        && left.is_active() == right.is_active()
        && left.written() == right.written()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Command {
    Begin,
    Append(u32),
    Read(usize),
    Finish,
}

/// Error variants are deliberately normalized: the decoder maps any failed
/// storage operation to its single Cache error. This theorem compares success
/// or rejection and read values, not individual SessionError variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observation {
    Silent,
    Accepted,
    Rejected,
    Word(u32),
}

/// Executable two-run proof harness over the actual Session implementation.
///
/// Previous histories and backing words may differ arbitrarily. Both requests
/// begin with empty histories and execute the same finite command/write trace.
/// Their observable storage results agree at every step, including unsuccessful
/// appends, stale/uninitialized reads, and repeated begin/finish operations.
/// Both entire backing stores are zeroed before the harness returns.
///
/// Identical commands and appended values are premises of this storage harness.
/// Separate decoder/generation/text proofs establish current-request content
/// dependence; this harness alone does not establish those stronger results.
pub fn replay_sessions(
    left: &mut Session<'_>, right: &mut Session<'_>, commands: &[Command],
    left_observations: &mut [Observation], right_observations: &mut [Observation],
)
    requires
        old(left).valid(), old(right).valid(),
        old(left).contents().len() == old(right).contents().len(),
        old(left_observations)@.len() == commands@.len(),
        old(right_observations)@.len() == commands@.len(),
    ensures
        related_sessions(final(left), final(right)),
        !final(left).is_active(), !final(right).is_active(),
        final(left).written().len() == 0, final(right).written().len() == 0,
        final(left).contents().len() == old(left).contents().len(),
        final(right).contents().len() == old(right).contents().len(),
        forall|i: int| 0 <= i < final(left).contents().len()
            ==> #[trigger] final(left).contents()[i] == 0,
        forall|i: int| 0 <= i < final(right).contents().len()
            ==> #[trigger] final(right).contents()[i] == 0,
        final(left_observations)@ == final(right_observations)@,
        final(left_observations)@.len() == commands@.len(),
{
    left.begin();
    right.begin();
    let mut i = 0usize;
    while i < commands.len()
        invariant
            related_sessions(left, right),
            left.contents().len() == old(left).contents().len(),
            right.contents().len() == old(right).contents().len(),
            i <= commands@.len(),
            left_observations@.len() == commands@.len(),
            right_observations@.len() == commands@.len(),
            forall|j: int| 0 <= j < i
                ==> #[trigger] left_observations@[j] == right_observations@[j],
        decreases commands.len() - i,
    {
        proof { left.properties(); right.properties(); }
        let (left_result, right_result) = match commands[i] {
            Command::Begin => {
                left.begin();
                right.begin();
                (Observation::Silent, Observation::Silent)
            },
            Command::Finish => {
                left.finish();
                right.finish();
                proof {
                    left.properties(); right.properties();
                    assert(left.written() =~= right.written());
                }
                (Observation::Silent, Observation::Silent)
            },
            Command::Append(word) => {
                let a = left.append(word);
                let b = right.append(word);
                let oa = match a { Ok(()) => Observation::Accepted, Err(_) => Observation::Rejected };
                let ob = match b { Ok(()) => Observation::Accepted, Err(_) => Observation::Rejected };
                (oa, ob)
            },
            Command::Read(index) => {
                let a = left.read(index);
                let b = right.read(index);
                let oa = match a { Ok(word) => Observation::Word(word), Err(_) => Observation::Rejected };
                let ob = match b { Ok(word) => Observation::Word(word), Err(_) => Observation::Rejected };
                (oa, ob)
            },
        };
        assert(left_result == right_result);
        left_observations[i] = left_result;
        right_observations[i] = right_result;
        i += 1;
    }
    proof { assert(left_observations@ =~= right_observations@); }
    left.finish();
    right.finish();
    proof {
        left.properties(); right.properties();
        assert(left.written() =~= right.written());
    }
}

/// Equal current writes and equal public geometry suffice for equal observable
/// cache state, regardless of any previous backing words or requests.
pub open spec fn related_caches(left: &LayeredCache<'_>, right: &LayeredCache<'_>) -> bool {
    left.valid() && right.valid()
        && left.layer_count() == right.layer_count()
        && left.position_capacity() == right.position_capacity()
        && left.record_words() == right.record_words()
        && left.is_active() == right.is_active()
        && left.completed_positions() == right.completed_positions()
        && left.pending_layer() == right.pending_layer()
        && left.written() == right.written()
}

/// Restart arbitrary prior cache histories with equal public geometry. Backing
/// words need not agree and are not wiped by begin; their old prefix is revoked.
pub fn begin_cache_pair(left: &mut LayeredCache<'_>, right: &mut LayeredCache<'_>)
    requires
        old(left).valid(), old(right).valid(),
        old(left).layer_count() == old(right).layer_count(),
        old(left).position_capacity() == old(right).position_capacity(),
        old(left).record_words() == old(right).record_words(),
    ensures related_caches(final(left), final(right)),
{
    left.begin();
    right.begin();
    assert(left.written() =~= right.written());
}

/// Coupling is preserved by each actual append of the same current-request
/// record, including out-of-order, malformed, inactive, and capacity failures.
pub fn append_cache_pair(
    left: &mut LayeredCache<'_>, right: &mut LayeredCache<'_>, layer: usize, record: &[u32],
) -> (results: (Observation, Observation))
    requires related_caches(old(left), old(right)),
    ensures related_caches(final(left), final(right)), results.0 == results.1,
{
    let a = left.append(layer, record);
    let b = right.append(layer, record);
    let oa = match a { Ok(()) => Observation::Accepted, Err(_) => Observation::Rejected };
    let ob = match b { Ok(()) => Observation::Accepted, Err(_) => Observation::Rejected };
    (oa, ob)
}

/// Finishing both traces revokes reads and clears each complete backing slice.
pub fn finish_cache_pair(left: &mut LayeredCache<'_>, right: &mut LayeredCache<'_>)
    requires related_caches(old(left), old(right)),
    ensures related_caches(final(left), final(right)),
        final(left).cleared(), final(right).cleared(),
        !final(left).is_active(), !final(right).is_active(),
{
    left.finish();
    right.finish();
    assert(left.written() =~= right.written());
}

/// Actual cache reads agree under the storage relation. Failed read variants
/// are normalized for the same reason as in replay_sessions.
pub fn read_cache_pair(
    left: &LayeredCache<'_>, right: &LayeredCache<'_>,
    layer: usize, position: usize, channel: usize,
) -> (results: (Observation, Observation))
    requires related_caches(left, right),
    ensures results.0 == results.1,
{
    let a = left.read(layer, position, channel);
    let b = right.read(layer, position, channel);
    let oa = match a { Ok(word) => Observation::Word(word), Err(_) => Observation::Rejected };
    let ob = match b { Ok(word) => Observation::Word(word), Err(_) => Observation::Rejected };
    (oa, ob)
}

/// The scoped record views used in attention agree word-for-word. References
/// remain tied to their own immutable cache borrows; no unrestricted backing view is exposed.
pub fn record_cache_pair<'a>(
    left: &'a LayeredCache<'_>, right: &'a LayeredCache<'_>, layer: usize, position: usize,
) -> (results: (Option<&'a [u32]>, Option<&'a [u32]>))
    requires related_caches(left, right),
    ensures match results {
        (Some(a), Some(b)) => a@ == b@,
        (None, None) => true,
        _ => false,
    },
{
    let a = left.record(layer, position);
    let b = right.record(layer, position);
    let oa = match a { Ok(words) => Some(words), Err(_) => None };
    let ob = match b { Ok(words) => Some(words), Err(_) => None };
    (oa, ob)
}

}
