//! Evaluate both subtrees of the public combining-class search tree.
use super::word;
#[cfg(verus_keep_ghost)]
use super::{single_search, word_value};
use vstd::prelude::*;

verus! {
#[inline(always)]
fn select_word(test: bool, yes: u32, no: u32) -> (out: u32)
    ensures out == if test { yes } else { no },
{
    let mask = core::hint::black_box(0u32.wrapping_sub(test as u32));
    assert(mask == if test { u32::MAX } else { 0u32 });
    let out = no ^ ((yes ^ no) & mask);
    assert(out == if test { yes } else { no }) by(bit_vector)
        requires out == no ^ ((yes ^ no) & mask), mask == if test { u32::MAX } else { 0u32 };
    out
}

#[inline(never)]
pub(super) fn lookup(table: &[u8;6480], cp: u32, low: usize, high: usize) -> (out: u32)
    requires low <= high <= 810,
    ensures out == match single_search(table@, 2, cp, low as int, high as int) {
        Some(at) => word_value(table@, at+1), None => 0,
    },
    decreases high-low,
{
    proof { reveal(single_search); }
    if low == high { return 0; }
    let mid = low + (high-low)/2;
    let key = word(table, 2*mid);
    let value = word(table, 2*mid+1);
    let left = lookup(table, cp, low, mid);
    let right = lookup(table, cp, mid+1, high);
    select_word(cp == key, value, select_word(cp < key, left, right))
}
}
