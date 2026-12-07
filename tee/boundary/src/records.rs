//! Verified validation of the actual decrypted record envelopes.
//!
//! These predicates do not establish ciphertext authenticity. They are called
//! only after the cryptographic wrapper reports successful authenticated decryption.
use vstd::prelude::*;

verus! {
pub const REQUEST_HEADER: usize = 9;
pub const RESPONSE_HEADER: usize = 10;

pub open spec fn request_valid(bytes: Seq<u8>, maximum: usize) -> bool {
    bytes.len() >= 9 && bytes.len() - 9 <= maximum && bytes[0] == 1
}

pub open spec fn response_valid(bytes: Seq<u8>, expected_id: Seq<u8>, maximum: usize) -> bool {
    expected_id.len() == 8 && bytes.len() >= 10 && bytes.len() - 10 <= maximum
        && bytes[0] == 2
        && (forall|i: int| 0 <= i < 8 ==> #[trigger] bytes[i + 1] == expected_id[i])
        && bytes[9] <= 3
        && (bytes[9] != 0 ==> bytes.len() == 10)
}

/// Total runtime predicate: rejection is precisely the negation of the contract.
pub fn validate_request(bytes: &[u8], maximum: usize) -> (accepted: bool)
    ensures accepted == request_valid(bytes@, maximum),
{
    bytes.len() >= REQUEST_HEADER
        && bytes.len() - REQUEST_HEADER <= maximum
        && bytes[0] == 1
}

/// Returns only a structurally valid status bound to the caller's expected ID.
pub fn validate_response(bytes: &[u8], expected_id: &[u8; 8], maximum: usize) -> (status: Option<u8>)
    ensures
        status.is_some() == response_valid(bytes@, expected_id@, maximum),
        match status {
            Some(s) => s == bytes@[9] && s <= 3
                && (s != 0 ==> bytes@.len() == RESPONSE_HEADER),
            None => !response_valid(bytes@, expected_id@, maximum),
        },
{
    if bytes.len() < RESPONSE_HEADER || bytes.len() - RESPONSE_HEADER > maximum
        || bytes[0] != 2 || bytes[9] > 3
        || (bytes[9] != 0 && bytes.len() != RESPONSE_HEADER) {
        return None;
    }
    let mut i = 0usize;
    while i < 8
        invariant
            i <= 8,
            bytes.len() >= RESPONSE_HEADER,
            bytes.len() - RESPONSE_HEADER <= maximum,
            bytes[0] == 2, bytes[9] <= 3,
            bytes[9] != 0 ==> bytes.len() == RESPONSE_HEADER,
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j + 1] == expected_id@[j],
        decreases 8 - i,
    {
        if bytes[i + 1] != expected_id[i] {
            assert(!response_valid(bytes@, expected_id@, maximum));
            return None;
        }
        i += 1;
    }
    Some(bytes[9])
}

/// The permitted non-success release contains no body, independently of any
/// previous or current plaintext in the rest of a reusable allocation.
pub proof fn error_response_has_no_body(bytes: Seq<u8>, id: Seq<u8>, maximum: usize)
    requires response_valid(bytes, id, maximum), bytes[9] != 0,
    ensures bytes.subrange(10, bytes.len() as int) == Seq::<u8>::empty(),
{
    assert(bytes.len() == 10);
    assert(bytes.subrange(10, bytes.len() as int) =~= Seq::<u8>::empty());
}

pub open spec fn token_count(bytes: Seq<u8>) -> int
    recommends bytes.len() >= 8,
{
    bytes[4] as int * 16777216 + bytes[5] as int * 65536
        + bytes[6] as int * 256 + bytes[7] as int
}

pub open spec fn inference_request_valid(bytes: Seq<u8>, maximum_input: usize, maximum_tokens: u32) -> bool {
    bytes.len() >= 8 && bytes.len() - 8 <= maximum_input
        && bytes[0] == 90 && bytes[1] == 78 && bytes[2] == 82 && bytes[3] == 49
        && 0 < token_count(bytes) <= maximum_tokens
}

/// Validate the exact v1 application envelope before UTF8 parsing or inference.
/// UTF8 validity is separately checked by Rust's standard library.
pub fn inference_tokens(bytes: &[u8], maximum_input: usize, maximum_tokens: u32) -> (tokens: Option<u32>)
    ensures
        tokens.is_some() == inference_request_valid(bytes@, maximum_input, maximum_tokens),
        match tokens {
            Some(n) => n as int == token_count(bytes@) && 0 < n <= maximum_tokens,
            None => !inference_request_valid(bytes@, maximum_input, maximum_tokens),
        },
{
    if bytes.len() < 8 || bytes.len() - 8 > maximum_input
        || bytes[0] != 90 || bytes[1] != 78 || bytes[2] != 82 || bytes[3] != 49 {
        return None;
    }
    let n = (bytes[4] as u32) * 16777216 + (bytes[5] as u32) * 65536
        + (bytes[6] as u32) * 256 + bytes[7] as u32;
    if n == 0 || n > maximum_tokens { None } else { Some(n) }
}

}
