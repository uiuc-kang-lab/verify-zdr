//! Explicit library specifications missing from this Verus release.
//! Rust bit conversions preserve representations; black_box returns its input.
//! The black_box model asserts no optimizer, timing, or side-channel protection.
//! No application/kernel implementation body is assumed here.
#![verus::trusted]
// The assume_specification macro generates proof-only unsafe glue.
#![allow(unsafe_code)]

use vstd::prelude::*;

verus! {
pub assume_specification [f32::to_bits](value: f32) -> (bits: u32)
    ensures bits == f32_to_bits(value),
    opens_invariants none
    no_unwind
;
pub assume_specification [f32::from_bits](bits: u32) -> (value: f32)
    ensures f32_to_bits(value) == bits,
    opens_invariants none
    no_unwind
;
pub assume_specification<T> [core::hint::black_box::<T>](value: T) -> (result: T)
    ensures result == value,
    opens_invariants none
    no_unwind
;
}
