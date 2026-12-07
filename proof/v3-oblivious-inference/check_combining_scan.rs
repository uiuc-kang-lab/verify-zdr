//! Verify the lookup against the original tokenizer search specification.
use confined_inference::tokenizer::verified_core::word;
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::verified_core::{single_search, word_value};
mod combining_scan;

use confined_inference::tokenizer::verified_tables::COMBINING;
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::verified_normalization::combining_value;
use vstd::prelude::*;

verus! {
pub fn enrolled_lookup(cp: u32) -> (result: u32)
    ensures result == combining_value(cp),
{
    combining_scan::lookup(COMBINING, cp, 0, 810)
}
}
