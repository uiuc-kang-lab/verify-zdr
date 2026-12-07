#![no_std]
//! Explicit standard-library premises for the tokenizer/service proof.
//!
//! This tiny crate is deliberately verified without --no-cheating, exported,
//! and imported by otherwise --no-cheating production-body checks. Its only
//! behavioral premise is Rust's safe UTF-8 conversion: exact bytes on success,
//! invalid UTF-8 on failure. The opaque Utf8Error declaration hides private
//! standard-library representation, not any executable tokenizer body.
//! The crate introduces no tokenizer, table, normalization, or BPE assumptions.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
// Rust keeps this standard-library type's fields private. The annotation makes
// its representation opaque; no executable tokenizer body is hidden here.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtf8Error(core::str::Utf8Error);

pub assume_specification[core::str::from_utf8](bytes: &[u8])
    -> (result: Result<&str, core::str::Utf8Error>)
    ensures match result {
        Ok(text) => text.spec_bytes() == bytes@ && vstd::utf8::valid_utf8(bytes@),
        Err(_) => !vstd::utf8::valid_utf8(bytes@),
    },
;

}
