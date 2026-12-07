//! Locate application bytes in a cumulative service-to-parent stream prefix.
use confined_boundary::offer::{self, HEADER, MAX_EVIDENCE};
use vstd::prelude::*;

verus! {

pub open spec fn handshake_end(wire: Seq<u8>) -> int {
    8 + offer::word(wire, 0) + 48
}

pub open spec fn complete_handshake(wire: Seq<u8>) -> bool {
    &&& wire.len() >= 4
    &&& HEADER < offer::word(wire, 0) <= HEADER + MAX_EVIDENCE
    &&& handshake_end(wire) <= wire.len()
    &&& offer::word(wire, 4 + offer::word(wire, 0)) == 48
}

// Relate the parsed boundary to the independently framed handshake for any cut.
pub proof fn framed_prefix(wire: Seq<u8>, offer_len: int, cut: int)
    requires
        HEADER < offer_len <= HEADER + MAX_EVIDENCE,
        56 + offer_len <= wire.len(),
        offer::word(wire, 0) == offer_len,
        offer::word(wire, 4 + offer_len) == 48,
        0 <= cut <= wire.len(),
    ensures
        complete_handshake(wire.take(cut)) == (cut >= 56 + offer_len),
        cut >= 56 + offer_len ==> handshake_end(wire.take(cut)) == 56 + offer_len,
{
    if cut >= 4 {
        assert(offer::word(wire.take(cut), 0) == offer_len);
        if cut >= 56 + offer_len {
            assert(offer::word(wire.take(cut), 4 + offer_len) == 48);
        }
    }
}

// previous is the addressed stream length before the latest packet.
// A packet can straddle either handshake frame or the first application byte.
pub fn response_bytes(prefix: &[u8], previous: usize) -> (out: &[u8])
    requires previous <= prefix.len(),
    ensures out@ == (if complete_handshake(prefix@) {
        prefix@.subrange(if previous > handshake_end(prefix@) {
            previous as int
        } else {
            handshake_end(prefix@)
        }, prefix@.len() as int)
    } else {
        Seq::<u8>::empty()
    }),
{
    let end = prefix.len();
    if end >= 4 {
        let offer_len = offer::read_word(prefix, 0) as usize;
        if HEADER < offer_len && offer_len <= HEADER + MAX_EVIDENCE {
            let second = 4 + offer_len;
            let response = second + 52;
            if end >= response && offer::read_word(prefix, second) == 48 {
                return &prefix[if previous > response { previous } else { response }..];
            }
        }
    }
    &prefix[end..]
}

}
