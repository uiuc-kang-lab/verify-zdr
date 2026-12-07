//! Verify the optimized scan and its schema check against the enrolled tokenizer.
pub use confined_inference::tokenizer;
use tokenizer::verified_tables::DECOMPOSITIONS;
use vstd::prelude::*;
mod verified_decomposition_scan;

verus! {
pub exec const ENROLLED: bool
    ensures ENROLLED == verified_decomposition_scan::schema(DECOMPOSITIONS@)
{
    verified_decomposition_scan::check_schema(DECOMPOSITIONS)
}
}

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(ENROLLED);
