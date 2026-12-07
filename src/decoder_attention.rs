//! Verified Qwen grouped-query attention over the request-local cache API.
use vstd::prelude::*;
use crate::layered_cache::LayeredCache;
use crate::session::SessionError;
use crate::{attention_kernels as ak, native_float as nf};

verus! {

pub open spec fn available(cache: &LayeredCache, layer: int, position: int) -> bool {
    cache.valid() && cache.is_active() && cache.layer_count() == 28
        && cache.record_words() == 2048 && 0 <= layer < 28
        && 0 <= position < 2048 && position < cache.position_capacity()
        && (position * 28 + layer + 1) * 2048 <= cache.written().len()
}

pub open spec fn keys(cache: Seq<u32>, layer: int, position: int, head: int) -> Seq<u32> {
    let start = (position * 28 + layer) * 2048 + (head / 2) * 128;
    cache.subrange(start, start + 128)
}

pub open spec fn word_value(word: u32) -> f32 { nf::canonical(nf::bits_value(word)) }

pub open spec fn value_word(cache: Seq<u32>, layer: int, position: int, head: int, channel: int) -> u32 {
    cache[(position * 28 + layer) * 2048 + 1024 + (head / 2) * 128 + channel]
}

pub open spec fn score(q: Seq<f32>, cache: Seq<u32>, layer: int, position: int, head: int) -> f32 {
    nf::div_value(ak::dot_keys_value(q.subrange(head * 128, (head + 1) * 128),
        keys(cache, layer, position, head), 128), crate::sqrt::sqrt_value(128.0f32))
}

pub open spec fn scores(q: Seq<f32>, cache: Seq<u32>, layer: int, position: int, head: int) -> Seq<f32> {
    Seq::new((position + 1) as nat, |t: int| score(q, cache, layer, t, head))
}

pub open spec fn partial(q: Seq<f32>, cache: Seq<u32>, layer: int, position: int,
    head: int, channel: int, count: nat) -> f32
    decreases count,
{
    if count == 0 { 0.0f32 } else {
        nf::add_value(partial(q, cache, layer, position, head, channel, (count - 1) as nat),
            nf::mul_value(ak::softmax_value(scores(q, cache, layer, position, head), count - 1),
                word_value(value_word(cache, layer, count - 1, head, channel))))
    }
}

pub open spec fn attention_value(q: Seq<f32>, cache: Seq<u32>, layer: int, position: int, index: int) -> f32 {
    partial(q, cache, layer, position, index / 128, index % 128, (position + 1) as nat)
}

pub open spec fn attention_model(q: Seq<f32>, cache: Seq<u32>, layer: int, position: int) -> Seq<f32> {
    Seq::new(2048, |i: int| attention_value(q, cache, layer, position, i))
}

pub proof fn canonical_cache_related(cache: Seq<u32>)
    ensures ak::related_words(cache, crate::decoder_cache::canonical_cache(cache)),
{
    let normalized = crate::decoder_cache::canonical_cache(cache);
    assert forall|i: int| 0 <= i < cache.len() implies word_value(#[trigger] cache[i])
        == word_value(normalized[i]) by {
        crate::decoder_cache::float_word_roundtrip(nf::canonical(nf::bits_value(cache[i])));
        nf::canonical_idempotent(nf::bits_value(cache[i]));
    }
}

pub proof fn score_congruent(q: Seq<f32>, c: Seq<u32>, other_q: Seq<f32>, other_c: Seq<u32>,
    layer: int, position: int, head: int)
    requires ak::related_floats(q, other_q), ak::related_words(c, other_c),
        q.len() == 2048, 0 <= layer < 28, 0 <= position,
        (position * 28 + layer + 1) * 2048 <= c.len(), 0 <= head < 16,
    ensures score(q, c, layer, position, head) == score(other_q, other_c, layer, position, head),
{
    let query = q.subrange(head * 128, (head + 1) * 128);
    let other_query = other_q.subrange(head * 128, (head + 1) * 128);
    let key = keys(c, layer, position, head);
    let other_key = keys(other_c, layer, position, head);
    assert(ak::related_floats(query, other_query)) by {
        assert forall|i: int| 0 <= i < 128 implies nf::canonical(#[trigger] query[i])
            == nf::canonical(other_query[i]) by {
            assert(query[i] == q[head * 128 + i]);
            assert(other_query[i] == other_q[head * 128 + i]);
        }
    }
    assert(ak::related_words(key, other_key)) by {
        assert forall|i: int| 0 <= i < 128 implies nf::canonical(nf::bits_value(#[trigger] key[i]))
            == nf::canonical(nf::bits_value(other_key[i])) by {
            let start = (position * 28 + layer) * 2048 + (head / 2) * 128;
            assert(key[i] == c[start + i]);
            assert(other_key[i] == other_c[start + i]);
        }
    }
    ak::dot_keys_congruent(query, key, other_query, other_key, 128);
}

pub proof fn scores_congruent(q: Seq<f32>, c: Seq<u32>, other_q: Seq<f32>, other_c: Seq<u32>,
    layer: int, position: int, head: int)
    requires ak::related_floats(q, other_q), ak::related_words(c, other_c),
        q.len() == 2048, 0 <= layer < 28, 0 <= position,
        (position * 28 + layer + 1) * 2048 <= c.len(), 0 <= head < 16,
    ensures scores(q, c, layer, position, head) == scores(other_q, other_c, layer, position, head),
{
    assert forall|t: int| 0 <= t <= position implies score(q, c, layer, t, head)
        == score(other_q, other_c, layer, t, head) by {
        score_congruent(q, c, other_q, other_c, layer, t, head);
    }
    assert(scores(q, c, layer, position, head) =~= scores(other_q, other_c, layer, position, head));
}

pub proof fn partial_congruent(q: Seq<f32>, c: Seq<u32>, other_q: Seq<f32>, other_c: Seq<u32>,
    layer: int, position: int, head: int, channel: int, count: nat)
    requires ak::related_floats(q, other_q), ak::related_words(c, other_c),
        q.len() == 2048, 0 <= layer < 28, 0 <= position,
        (position * 28 + layer + 1) * 2048 <= c.len(), 0 <= head < 16,
        0 <= channel < 128, count <= position + 1,
    ensures partial(q, c, layer, position, head, channel, count)
        == partial(other_q, other_c, layer, position, head, channel, count),
    decreases count,
{
    if count > 0 {
        partial_congruent(q, c, other_q, other_c, layer, position, head, channel, (count - 1) as nat);
        scores_congruent(q, c, other_q, other_c, layer, position, head);
        let index = ((count - 1) * 28 + layer) * 2048 + 1024 + (head / 2) * 128 + channel;
        assert(0 <= index < c.len());
        assert(word_value(c[index]) == word_value(other_c[index]));
    }
}

/// Different NaN signs/payloads in actual K/V words cannot affect the modeled
/// attention result. Signed zeros remain distinct in both input relations.
pub proof fn attention_congruent(q: Seq<f32>, c: Seq<u32>, other_q: Seq<f32>, other_c: Seq<u32>,
    layer: int, position: int, index: int)
    requires ak::related_floats(q, other_q), ak::related_words(c, other_c),
        q.len() == 2048, 0 <= layer < 28, 0 <= position,
        (position * 28 + layer + 1) * 2048 <= c.len(), 0 <= index < 2048,
    ensures attention_value(q, c, layer, position, index) == attention_value(other_q, other_c, layer, position, index),
{
    partial_congruent(q, c, other_q, other_c, layer, position, index / 128, index % 128, (position + 1) as nat);
}

fn score_head(cache: &LayeredCache, layer: usize, position: usize, head: usize,
    q: &[f32], work: &mut [f32]) -> (result: Result<(), SessionError>)
    requires nf::native_model(), available(cache, layer as int, position as int),
        head < 16, q.len() == 2048, old(work).len() == position + 1,
    ensures result is Ok, final(work).len() == old(work).len(),
        forall|t: int| 0 <= t < final(work).len() ==>
            nf::canonical(#[trigger] final(work)@[t]) == score(q@, cache.written(), layer as int, t, head as int),
{
    let scale = crate::sqrt::sqrtf(128.0f32);
    let mut t = 0usize;
    while t <= position
        invariant nf::native_model(), available(cache, layer as int, position as int),
            head < 16, q.len() == 2048, work.len() == position + 1,
            work.len() == old(work).len(), t <= position + 1,
            scale == crate::sqrt::sqrt_value(128.0f32),
            forall|j: int| 0 <= j < t ==> nf::canonical(#[trigger] work@[j])
                == score(q@, cache.written(), layer as int, j, head as int),
        decreases position + 1 - t,
    {
        let record = match cache.record(layer, t) { Ok(r) => r, Err(e) => return Err(e) };
        let start = (head / 2) * 128;
        let k = &record[start..start + 128];
        let query = &q[head * 128..(head + 1) * 128];
        assert(k@ =~= keys(cache.written(), layer as int, t as int, head as int));
        let dot = ak::dot_keys(query, k);
        proof { nf::canonical_idempotent(dot); }
        work[t] = nf::div(dot, scale);
        t += 1;
    }
    Ok(())
}

fn run_head(cache: &LayeredCache, layer: usize, position: usize, head: usize,
    q: &[f32], work: &mut [f32], out: &mut [f32]) -> (result: Result<(), SessionError>)
    requires nf::native_model(), available(cache, layer as int, position as int),
        head < 16, q.len() == 2048, old(work).len() == position + 1, old(out).len() == 128,
    ensures result is Ok, final(work).len() == old(work).len(), final(out).len() == 128,
        forall|d: int| 0 <= d < 128 ==> nf::canonical(#[trigger] final(out)@[d])
            == partial(q@, cache.written(), layer as int, position as int, head as int, d, (position + 1) as nat),
        forall|t: int| 0 <= t < final(work).len() ==> nf::canonical(#[trigger] final(work)@[t])
            == ak::softmax_value(scores(q@, cache.written(), layer as int, position as int, head as int), t),
{
    match score_head(cache, layer, position, head, q, work) { Ok(()) => (), Err(e) => return Err(e) };
    let ghost original_scores = work@;
    let ghost modeled_scores = scores(q@, cache.written(), layer as int, position as int, head as int);
    assert(ak::related_floats(original_scores, modeled_scores)) by {
        assert forall|t: int| 0 <= t < work.len() implies
            nf::canonical(#[trigger] original_scores[t]) == nf::canonical(modeled_scores[t]) by {
            nf::canonical_idempotent(original_scores[t]);
        }
    }
    ak::softmax(work);
    assert forall|t: int| 0 <= t < work.len() implies nf::canonical(#[trigger] work@[t])
        == ak::softmax_value(modeled_scores, t) by {
        ak::softmax_congruent(original_scores, modeled_scores, t);
    }
    let mut d = 0usize;
    proof { nf::canonical_zero(); }
    while d < 128
        invariant out.len() == 128, d <= 128,
            forall|j: int| 0 <= j < d ==> #[trigger] out@[j] == 0.0f32,
        decreases 128 - d,
    { out[d] = 0.0f32; d += 1; }
    let mut t = 0usize;
    while t <= position
        invariant nf::native_model(), available(cache, layer as int, position as int),
            head < 16, q.len() == 2048, out.len() == 128, work.len() == position + 1,
            t <= position + 1, work.len() == old(work).len(),
            forall|j: int| 0 <= j < work.len() ==> nf::canonical(#[trigger] work@[j])
                == ak::softmax_value(modeled_scores, j),
            modeled_scores == scores(q@, cache.written(), layer as int, position as int, head as int),
            forall|j: int| 0 <= j < 128 ==> nf::canonical(#[trigger] out@[j])
                == partial(q@, cache.written(), layer as int, position as int, head as int, j, t as nat),
        decreases position + 1 - t,
    {
        let record = match cache.record(layer, t) { Ok(r) => r, Err(e) => return Err(e) };
        let start = 1024 + (head / 2) * 128;
        let values = &record[start..start + 128];
        let ghost previous = out@;
        ak::accumulate(out, values, work[t]);
        assert forall|j: int| 0 <= j < 128 implies nf::canonical(#[trigger] out@[j])
            == partial(q@, cache.written(), layer as int, position as int, head as int, j, (t + 1) as nat) by {
            assert(values@[j] == value_word(cache.written(), layer as int, t as int, head as int, j));
            nf::canonical_idempotent(previous[j]);
            nf::canonical_idempotent(work@[t as int]);
            nf::canonical_idempotent(nf::bits_value(values@[j]));
        }
        t += 1;
    }
    Ok(())
}

/// Reads only cache records proved initialized in the current request; both
/// incoming output and the used score prefix may contain arbitrary old words.
pub fn run(cache: &LayeredCache, layer: usize, position: usize, q: &[f32],
    scores_work: &mut [f32], out: &mut [f32]) -> (result: Result<(), SessionError>)
    requires nf::native_model(), available(cache, layer as int, position as int),
        q.len() == 2048, old(out).len() == 2048, old(scores_work).len() >= position + 1,
    ensures result is Ok, final(out).len() == 2048,
        final(scores_work).len() == old(scores_work).len(),
        nf::canonical_seq(final(out)@) == attention_model(nf::canonical_seq(q@),
            crate::decoder_cache::canonical_cache(cache.written()), layer as int, position as int),
        forall|i: int| 0 <= i < 2048 ==> nf::canonical(#[trigger] final(out)@[i])
            == attention_value(q@, cache.written(), layer as int, position as int, i),
        forall|i: int| position < i < final(scores_work).len() ==>
            #[trigger] final(scores_work)@[i] == old(scores_work)@[i],
{
    let mut head = 0usize;
    while head < 16
        invariant nf::native_model(), available(cache, layer as int, position as int),
            q.len() == 2048, out.len() == 2048, scores_work.len() >= position + 1,
            scores_work.len() == old(scores_work).len(), head <= 16,
            forall|i: int| 0 <= i < head * 128 ==> nf::canonical(#[trigger] out@[i])
                == attention_value(q@, cache.written(), layer as int, position as int, i),
            forall|i: int| position < i < scores_work.len() ==>
                #[trigger] scores_work@[i] == old(scores_work)@[i],
        decreases 16 - head,
    {
        let ghost previous = out@;
        let result = run_head(cache, layer, position, head, q,
            &mut scores_work[..position + 1], &mut out[head * 128..(head + 1) * 128]);
        match result { Ok(()) => (), Err(e) => return Err(e) };
        assert forall|i: int| head * 128 <= i < (head + 1) * 128 implies
            nf::canonical(#[trigger] out@[i]) == attention_value(q@, cache.written(), layer as int, position as int, i) by {
            assert(i / 128 == head && i % 128 == i - head * 128) by(nonlinear_arith)
                requires head * 128 <= i < (head + 1) * 128;
        }
        head += 1;
    }
    proof {
        nf::canonical_seq_idempotent(q@);
        assert(ak::related_floats(q@, nf::canonical_seq(q@)));
        canonical_cache_related(cache.written());
        assert forall|i: int| 0 <= i < 2048 implies nf::canonical(#[trigger] out@[i])
            == attention_model(nf::canonical_seq(q@), crate::decoder_cache::canonical_cache(cache.written()),
                layer as int, position as int)[i] by {
            attention_congruent(q@, cache.written(), nf::canonical_seq(q@),
                crate::decoder_cache::canonical_cache(cache.written()), layer as int, position as int, i);
        }
        assert(nf::canonical_seq(out@) =~= attention_model(nf::canonical_seq(q@),
            crate::decoder_cache::canonical_cache(cache.written()), layer as int, position as int));
    }
    Ok(())
}

} // verus!
