//! Eligibility of an authenticated fixed-width V3 response before the checkpoint.
use confined_inference::{qwen3::VOCAB, v3_wire::{ANSWER, RESPONSE_BYTES}};

#[inline(never)]
pub fn qualifies(record: &[u8; RESPONSE_BYTES]) -> bool {
    let tag = u32::from_be_bytes(record[0..4].try_into().unwrap());
    let count = u32::from_be_bytes(record[4..8].try_into().unwrap());
    let first = u32::from_be_bytes(record[8..12].try_into().unwrap());
    let second = u32::from_be_bytes(record[12..16].try_into().unwrap());
    let padded_error = (count | first | second) == 0;
    let eos = (first == 151643) | (first == 151645);
    let one = (count == 1) & eos & (second == 0);
    let two = (count == 2) & !eos;
    let valid_ids = (first < VOCAB as u32) & (second < VOCAB as u32);
    (tag == ANSWER) & (padded_error | (valid_ids & (one | two)))
}
