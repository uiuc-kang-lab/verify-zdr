//! Narrow contracts for Rust's UTF-8 boundary, separate from tokenizer code.
//!
//! `core::str::from_utf8` is a standard-library assumption, like vstd's existing
//! `str::as_bytes` specification. This does not assume any normalization, BPE,
//! token selection, table lookup, or tokenizer cleanup behavior. The checked
//! wrapper below only maps the standard-library error to the public error enum.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
use super::TokenizerError;
#[cfg(verus_keep_ghost)]
extern crate tokenizer_std_specs;

verus! {

pub fn utf8(bytes: &[u8]) -> (result: Result<&str, TokenizerError>)
    ensures match result {
        Ok(text) => text.spec_bytes() == bytes@ && vstd::utf8::valid_utf8(bytes@),
        Err(e) => e == TokenizerError::InvalidToken && !vstd::utf8::valid_utf8(bytes@),
    },
{
    match core::str::from_utf8(bytes) {
        Ok(text) => Ok(text),
        Err(_) => Err(TokenizerError::InvalidToken),
    }
}

}
