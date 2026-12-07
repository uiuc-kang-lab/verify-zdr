//! Validate the prefix of the same allocation subsequently borrowed by the packer.
use super::{tokenizer, TokenizerError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn text(buffer:&[u8;136],used:usize)->(result:Result<&str,TokenizerError>)
    ensures match result {
        Ok(s) => used<=133 && s.spec_bytes()==buffer@.take(used as int)
            && vstd::utf8::valid_utf8(s.spec_bytes()),
        Err(_) => used>133 || !vstd::utf8::valid_utf8(buffer@.take(used as int)),
    },
{
    if used>133 { return Err(TokenizerError::OutputTooSmall); }
    let prefix=&buffer[..used];
    assert(prefix@ =~= buffer@.take(used as int));
    tokenizer::utf8(prefix)
}
}
