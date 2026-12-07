//! Drive a reached receipt gate from the client's protected open and production record parser.
use crate::application_frame::{self as frame, Phase};
use crate::application_lane::{Lane, Stage};
use crate::records;
use vstd::prelude::*;

verus! {

pub open spec fn attempt(ciphertext_len: nat, count: Option<usize>, plaintext: Seq<u8>,
                         id: Seq<u8>, maximum: usize) -> bool {
    &&& maximum <= 61440
    &&& 26 <= ciphertext_len <= maximum + 26
    &&& ciphertext_len == plaintext.len() + 16
    &&& count is Some && count.unwrap() == plaintext.len()
    &&& records::response_valid(plaintext, id, maximum)
}

pub fn apply(lane: &mut Lane, ciphertext_len: usize, count: Option<usize>, plaintext: &[u8],
             id: &[u8;8], maximum: usize) -> (private_status: Option<u8>)
    requires old(lane).valid(), old(lane).stage() == Stage::ReceiptDecision,
    ensures final(lane).valid(), final(lane).same_owner(old(lane)),
        private_status.is_some() == attempt(ciphertext_len as nat, count, plaintext@, id@, maximum),
        match private_status {
            Some(code) => code == plaintext@[9] && code <= 3 && (code != 0 ==> plaintext.len() == 10)
                && final(lane).stage() == Stage::Writing(Phase::Receipt)
                && final(lane).writer_wire() == frame::frame(old(lane).held_receipt().unwrap()),
            None => final(lane).stage() == Stage::Closed,
        },
{
    let status = if maximum <= 61440 && ciphertext_len >= 26 && ciphertext_len <= maximum + 26
            && plaintext.len() == ciphertext_len - 16 && count == Some(plaintext.len()) {
        records::validate_response(plaintext, id, maximum)
    } else { None };
    lane.receipt_decision(status.is_some());
    status
}
}
