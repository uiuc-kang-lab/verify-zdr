//! Validate the admitted bytes in their final template allocation.
use super::{fixed_suffix,tokenizer,Formatted,TokenizerError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8;
#[cfg(verus_keep_ghost)]
use super::valid_literals;

verus! {
pub(crate) fn finish<'a>(buffer:&'a mut [u8;136],len:usize)->(out:Result<Formatted<'a>,TokenizerError>)
    ensures ({
        let user=old(buffer)@.subrange(17,17+len as int);
        &&& out.is_ok()==(len<=64 && utf8::valid_utf8(user))
        &&& out matches Ok(v) ==> v.size()==69+len &&
            v.content()==tokenizer::format_bytes(None,user) &&
            (valid_literals() ==> utf8::valid_utf8(v.content()))
    }),
{
    if len>64 {return Err(TokenizerError::OutputTooSmall);}
    let ghost user=buffer@.subrange(17,17+len as int);
    let input=&buffer[17..17+len];
    assert(input@ =~= user);
    tokenizer::utf8(input)?;
    let prefix=b"<|im_start|>user\n";
    buffer[..17].copy_from_slice(prefix);
    assert(buffer@.subrange(17,17+len as int) =~= user);
    fixed_suffix::place(buffer,len);
    let n=69+len;
    proof {
        let a=prefix@;
        let b=b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@;
        assert(buffer@.take(n as int) =~= a+user+b);
        assert(tokenizer::format_bytes(None,user) =~= a+user+b);
        if valid_literals() {
            utf8::valid_utf8_concat(a,user);
            utf8::valid_utf8_concat(a+user,b);
        }
    }
    Ok(Formatted{buffer,used:n})
}
}
