//! Verified packing of a decoder's current key/value vectors into its cache.
//! The local packing record is logically cleared before returning.
use vstd::prelude::*;
use crate::layered_cache::LayeredCache;
use crate::session::SessionError;
#[cfg(verus_keep_ghost)]
use crate::native_float::{bits_of, bits_value, canonical, canonical_seq, canonical_idempotent};

verus! {

pub open spec fn kv_words(k: Seq<f32>, v: Seq<f32>) -> Seq<u32> {
    Seq::new(k.len() + v.len(), |i: int| if i < k.len() {
        f32_to_bits(k[i])
    } else {
        f32_to_bits(v[i - k.len()])
    })
}

pub open spec fn canonical_cache(words: Seq<u32>) -> Seq<u32> {
    Seq::new(words.len(), |i: int| f32_to_bits(canonical(bits_value(words[i]))))
}

pub open spec fn canonical_words(values: Seq<f32>) -> Seq<u32> {
    Seq::new(values.len(), |i: int| f32_to_bits(canonical(values[i])))
}

pub proof fn float_word_roundtrip(value: f32)
    ensures bits_value(f32_to_bits(value)) == value,
{
    assert(bits_of(value) == f32_to_bits(value));
    assert(exists|v: f32| #[trigger] bits_of(v) == f32_to_bits(value));
}

pub proof fn canonical_pack(k: Seq<f32>, v: Seq<f32>)
    ensures canonical_cache(kv_words(k, v)) == canonical_words(k + v),
{
    assert forall|i: int| 0 <= i < k.len() + v.len() implies
        #[trigger] canonical_cache(kv_words(k, v))[i] == canonical_words(k + v)[i] by {
        if i < k.len() { float_word_roundtrip(k[i]); }
        else { float_word_roundtrip(v[i - k.len()]); }
    }
    assert(canonical_cache(kv_words(k, v)) =~= canonical_words(k + v));
}

pub proof fn canonical_cache_concat(a: Seq<u32>, b: Seq<u32>)
    ensures canonical_cache(a + b) == canonical_cache(a) + canonical_cache(b),
{
    assert(canonical_cache(a + b) =~= canonical_cache(a) + canonical_cache(b));
}

pub proof fn canonical_pack_normalized(k: Seq<f32>, v: Seq<f32>)
    ensures canonical_words(k + v) == kv_words(canonical_seq(k), canonical_seq(v)),
{
    assert(canonical_words(k + v) =~= kv_words(canonical_seq(k), canonical_seq(v)));
}

pub proof fn canonical_words_normalize(k: Seq<f32>, v: Seq<f32>)
    ensures canonical_words(k + v) == canonical_words(canonical_seq(k) + canonical_seq(v)),
{
    assert forall|i: int| 0 <= i < k.len() + v.len() implies
        #[trigger] canonical_words(k + v)[i] == canonical_words(canonical_seq(k) + canonical_seq(v))[i] by {
        if i < k.len() { canonical_idempotent(k[i]); }
        else { canonical_idempotent(v[i - k.len()]); }
    }
    assert(canonical_words(k + v) =~= canonical_words(canonical_seq(k) + canonical_seq(v)));
}

pub proof fn canonical_cache_idempotent(words: Seq<u32>)
    ensures canonical_cache(canonical_cache(words)) == canonical_cache(words),
{
    assert forall|i: int| 0 <= i < words.len() implies
        #[trigger] canonical_cache(canonical_cache(words))[i] == canonical_cache(words)[i] by {
        let value = bits_value(words[i]);
        float_word_roundtrip(canonical(value));
        canonical_idempotent(value);
    }
    assert(canonical_cache(canonical_cache(words)) =~= canonical_cache(words));
}

/// Requires the exact next publication slot, so the checked cache append must
/// succeed. Every word is freshly constructed from current inputs before it is
/// published, and the entire temporary record is cleared after publication.
pub fn append_kv(cache: &mut LayeredCache, layer: usize, k: &[f32], v: &[f32])
    -> (result: Result<(), SessionError>)
    requires old(cache).valid(), old(cache).is_active(),
        old(cache).record_words() == 2048,
        old(cache).pending_layer() == layer,
        old(cache).completed_positions() < old(cache).position_capacity(),
        k.len() == 1024, v.len() == 1024,
    ensures result is Ok, final(cache).valid(), final(cache).is_active(),
        final(cache).written() == old(cache).written() + kv_words(k@, v@),
        final(cache).layer_count() == old(cache).layer_count(),
        final(cache).position_capacity() == old(cache).position_capacity(),
        final(cache).record_words() == old(cache).record_words(),
        final(cache).completed_positions() == if old(cache).pending_layer() == old(cache).layer_count() - 1 {
            old(cache).completed_positions() + 1
        } else { old(cache).completed_positions() },
        final(cache).pending_layer() == if old(cache).pending_layer() == old(cache).layer_count() - 1 {
            0
        } else { old(cache).pending_layer() + 1 },
        canonical_cache(final(cache).written()) == canonical_cache(old(cache).written()) + canonical_words(k@ + v@),
        canonical_cache(final(cache).written()) == canonical_cache(old(cache).written())
            + canonical_words(canonical_seq(k@) + canonical_seq(v@)),
{
    let mut record = [0u32; 2048];
    let mut i = 0usize;
    while i < 1024
        invariant i <= 1024, k.len() == 1024, v.len() == 1024,
            forall|j: int| 0 <= j < i ==> #[trigger] record@[j] == f32_to_bits(k@[j]),
            forall|j: int| 0 <= j < i ==> #[trigger] record@[1024 + j] == f32_to_bits(v@[j]),
        decreases 1024 - i,
    {
        record[i] = k[i].to_bits();
        record[1024 + i] = v[i].to_bits();
        i += 1;
    }
    assert forall|j: int| 0 <= j < 2048 implies #[trigger] record@[j] == kv_words(k@, v@)[j] by {
        if j < 1024 { assert(record@[j] == f32_to_bits(k@[j])); }
        else { assert(record@[1024 + (j - 1024)] == f32_to_bits(v@[j - 1024])); }
    }
    assert(record@ =~= kv_words(k@, v@));
    let result = cache.append(layer, &record);
    let mut i = 0usize;
    while i < 2048
        invariant i <= 2048, forall|j: int| 0 <= j < i ==> #[trigger] record@[j] == 0u32,
        decreases 2048 - i,
    {
        record[i] = 0;
        i += 1;
    }
    assert(forall|j: int| 0 <= j < record@.len() ==> #[trigger] record@[j] == 0u32);
    // Keep the cleared stack record observable through the end of the V3 append.
    #[cfg(feature = "v3-oblivious")]
    let _ = core::hint::black_box(&record);
    proof {
        canonical_pack(k@, v@);
        canonical_words_normalize(k@, v@);
        canonical_cache_concat(old(cache).written(), kv_words(k@, v@));
    }
    result
}
}
