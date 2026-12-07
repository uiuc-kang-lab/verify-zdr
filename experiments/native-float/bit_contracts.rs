//! Only Rust's representation-preserving bit conversions are specified here.
//! No arithmetic, application implementation, or determinism axiom is trusted.
#![verus::trusted]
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
}
