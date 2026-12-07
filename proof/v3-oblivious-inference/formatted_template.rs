//! The only constructor takes a valid Rust string and the fixed chat formatter.
use super::{tokenizer,TokenizerError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{string::StringSliceAdditionalSpecFns,utf8};

verus! {
pub(crate) struct Formatted<'a> {
    buffer: &'a [u8;136],
    used: usize,
}

impl<'a> Formatted<'a> {
    pub(crate) closed spec fn content(&self)->Seq<u8> { self.buffer@.take(self.used as int) }
    pub(crate) closed spec fn size(&self)->usize { self.used }

    pub(crate) fn parts(&self)->(out:(&[u8;136],usize))
        ensures out.0@.take(out.1 as int)==self.content(), out.1==self.size(),
    { (self.buffer,self.used) }
}

pub(crate) open spec fn valid_literals()->bool {
    utf8::valid_utf8(b"<|im_start|>user\n"@) &&
    utf8::valid_utf8(b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@)
}

// Evaluated by the proof control on the same literals as the formatter.
pub(crate) fn check_literals()->(ok:bool)
    ensures ok==valid_literals(),
{
    tokenizer::utf8(b"<|im_start|>user\n").is_ok() &&
        tokenizer::utf8(b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n").is_ok()
}

pub(crate) fn format<'a>(user:&str,buffer:&'a mut [u8;136])->(out:Result<Formatted<'a>,TokenizerError>)
    ensures
        out.is_ok() == (user.spec_bytes().len()<=64),
        out matches Ok(value) ==> value.size()<=133 && value.content()==tokenizer::format_bytes(None,user.spec_bytes())
            && (valid_literals() ==> utf8::valid_utf8(value.content())),
{
    let prefix=&mut buffer[..133];
    let used=tokenizer::format_chat(None,user,prefix)?;
    assert(buffer@.take(used as int) =~= tokenizer::format_bytes(None,user.spec_bytes()));
    proof { if valid_literals() {
        let a=b"<|im_start|>user\n"@;
        let b=b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@;
        utf8::encode_utf8_valid_utf8(user@);
        utf8::valid_utf8_concat(a,user.spec_bytes());
        utf8::valid_utf8_concat(a+user.spec_bytes(),b);
        assert(tokenizer::format_bytes(None,user.spec_bytes()) =~= a+user.spec_bytes()+b);
    } }
    Ok(Formatted{buffer,used})
}
}
