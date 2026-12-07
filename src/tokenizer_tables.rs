//! Immutable public tokenizer tables, with checked executable accesses.
//! Opacity limits proof expansion; it does not replace any executable body.
//! The proof identifies these table values, but does not certify their HF origin.
use vstd::prelude::*;
use super::{TokenizerError, VOCABULARY, BASE_VOCABULARY};
use super::verified_core::word;
#[cfg(verus_keep_ghost)]
use super::verified_core::word_value;

verus! {

#[verifier::opaque]
pub const OFFSETS: &[u8; 606680] = include_bytes!("../models/tokenizer/offsets.bin");
#[verifier::opaque]
pub const BYTES: &[u8; 976309] = include_bytes!("../models/tokenizer/bytes.bin");
#[verifier::opaque]
pub const BYTE_TOKENS: &[u8; 1024] = include_bytes!("../models/tokenizer/byte_tokens.bin");
#[verifier::opaque]
pub const MERGES: &[u8; 2422192] = include_bytes!("../models/tokenizer/merges.bin");
#[verifier::opaque]
pub const LETTERS: &[u8; 5416] = include_bytes!("../models/tokenizer/letters.bin");
#[verifier::opaque]
pub const NUMBERS: &[u8; 1152] = include_bytes!("../models/tokenizer/numbers.bin");
#[verifier::opaque]
pub const SPACES: &[u8; 80] = include_bytes!("../models/tokenizer/spaces.bin");
#[verifier::opaque]
pub const DECOMPOSITIONS: &[u8; 49440] = include_bytes!("../models/tokenizer/decompositions.bin");
#[verifier::opaque]
pub const COMPOSITIONS: &[u8; 11280] = include_bytes!("../models/tokenizer/compositions.bin");
#[verifier::opaque]
pub const COMBINING: &[u8; 6480] = include_bytes!("../models/tokenizer/combining.bin");

pub open spec fn special(id: u32) -> bool { BASE_VOCABULARY <= id < 151_657 }

pub fn is_special(id: u32) -> (result: bool)
    ensures result == special(id),
{ BASE_VOCABULARY <= id && id < 151_657 }

pub open spec fn token_model(id: u32) -> Result<Seq<u8>, TokenizerError> {
    if id >= VOCABULARY { Err(TokenizerError::InvalidToken) }
    else {
        let start = word_value(OFFSETS@, id as int) as int;
        let end = word_value(OFFSETS@, id as int + 1) as int;
        if start <= end && end <= BYTES@.len() { Ok(BYTES@.subrange(start, end)) }
        else { Err(TokenizerError::InvalidToken) }
    }
}

/// Return a table slice after checking both offsets. Malformed public tables
/// fail closed instead of requiring an unchecked validity premise.
pub fn token_bytes(id: u32) -> (result: Result<&'static [u8], TokenizerError>)
    ensures match result {
        Ok(bytes) => token_model(id) == Ok(bytes@),
        Err(e) => token_model(id) == Err(e),
    },
{
    if id >= VOCABULARY { return Err(TokenizerError::InvalidToken); }
    let start = word(OFFSETS, id as usize) as usize;
    let end = word(OFFSETS, id as usize + 1) as usize;
    if start > end || end > BYTES.len() { return Err(TokenizerError::InvalidToken); }
    Ok(&BYTES[start..end])
}

}
