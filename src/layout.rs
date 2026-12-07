//! Budget for designated u32 workspace regions; excludes weights, stack and runtime.
use vstd::prelude::*;
verus! {
#[derive(Debug, PartialEq, Eq)]
pub struct Layout {
    pub cache_words: usize,
    pub output_start: usize,
    pub scratch_start: usize,
    pub total_words: usize,
    pub total_bytes: usize,
}

/// Each cache record contains all K/V words for one position in a chosen layout.
/// Output IDs and scratch words occupy disjoint, adjacent ranges after the cache.
pub fn plan(records: usize, record_words: usize, output_words: usize,
    scratch_words: usize, byte_budget: usize) -> (result: Option<Layout>)
    ensures
        (result is Some) <==> (
            (records as int * record_words + output_words + scratch_words) * 4 <= byte_budget),
        match result {
            Some(p) => {
                &&& p.cache_words == records as int * record_words
                &&& p.output_start == p.cache_words
                &&& p.scratch_start == p.output_start as int + output_words
                &&& p.total_words == p.scratch_start as int + scratch_words
                &&& p.total_bytes == p.total_words as int * 4
                &&& p.total_bytes <= byte_budget
                &&& p.output_start <= p.scratch_start <= p.total_words
            },
            None => true,
        },
{
    let cache = match records.checked_mul(record_words) { Some(v) => v, None => return None };
    let scratch_start = match cache.checked_add(output_words) { Some(v) => v, None => return None };
    let total_words = match scratch_start.checked_add(scratch_words) { Some(v) => v, None => return None };
    let total_bytes = match total_words.checked_mul(4) { Some(v) => v, None => return None };
    if total_bytes > byte_budget { return None; }
    Some(Layout { cache_words: cache, output_start: cache, scratch_start, total_words, total_bytes })
}
}
