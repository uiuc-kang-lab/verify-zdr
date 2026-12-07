//! Carry the successful emitter postcondition into the token driver.
use super::{fixed_normalized_bytes,normalized_view::Text, TokenizerError};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_normalization::encode_from;
use vstd::prelude::*;

verus! {
#[inline(never)]
pub(super) fn emit<'a>(chars:&[u32],count:usize,bytes:&'a mut [u8])->(out:Result<Text<'a>,TokenizerError>)
    requires count<=165<=chars.len(), old(bytes).len()==261,
    ensures match out {
        Ok(v)=>encode_from(chars@.take(count as int),0,Seq::empty(),261)==Ok(v.spec_bytes()),
        Err(e)=>encode_from(chars@.take(count as int),0,Seq::empty(),261)==Err(e),
    },
{
    let len=fixed_normalized_bytes::bounded(chars,count,bytes)?;
    Ok(Text::new(&bytes[..len]))
}
}

verus! {
#[inline(never)]
pub(super) fn encode_composed(chars:&mut [u32],count:usize,bytes:&mut [u8],output:&mut [u32])
    ->(out:Result<usize,TokenizerError>)
    requires count<=165<=old(chars).len(), old(bytes).len()==261,
        crate::tokenizer::verified_core::zero_words(old(output)@),
    ensures final(output).len()==old(output).len(),final(chars).len()==old(chars).len(),
        match encode_from(old(chars)@.take(count as int),0,Seq::empty(),261) {
            Err(e)=>out==Err(e),
            Ok(b)=>match out {
                Ok(n)=>n<=final(output).len() &&
                    crate::tokenizer::verified_encode::encode_tokens(b,old(chars).len() as nat,old(output).len() as nat)
                        ==Ok(final(output)@.take(n as int)) &&
                    crate::tokenizer::verified_core::zero_words(final(output)@.skip(n as int)),
                Err(e)=>crate::tokenizer::verified_encode::encode_tokens(b,old(chars).len() as nat,old(output).len() as nat)==Err(e),
            },
        },
{
    let view=emit(chars,count,bytes)?;
    super::byte_tokenizer::encode(view,output,chars)
}
}
