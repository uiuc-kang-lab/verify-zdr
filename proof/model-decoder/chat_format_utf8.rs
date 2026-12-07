use vstd::prelude::*;
use vstd::utf8::{valid_utf8, valid_utf8_concat};

verus! {

proof fn ascii_is_utf8(b: Seq<u8>)
    requires forall|i:int| 0 <= i < b.len() ==> #[trigger] b[i] < 128,
    ensures valid_utf8(b),
{
    assert(b[..0] =~= Seq::<u8>::empty());
    assert(b[..b.len() as int] =~= b);
    vstd::utf8::partial_valid_utf8_extend_ascii_block(b,0,b.len() as int);
}

pub proof fn accepted_template_is_utf8(system: Option<Seq<u8>>, user: Seq<u8>)
    requires valid_utf8(user), match system { Some(s) => valid_utf8(s), None => true },
    ensures valid_utf8(format_bytes(system, user)),
{
    let sh = b"<|im_start|>system\n"@;
    let se = b"<|im_end|>\n"@;
    let uh = b"<|im_start|>user\n"@;
    let tail = b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@;
    reveal_byteslit(b"<|im_start|>system\n");
    ascii_is_utf8(sh);
    reveal_byteslit(b"<|im_end|>\n");
    ascii_is_utf8(se);
    reveal_byteslit(b"<|im_start|>user\n");
    ascii_is_utf8(uh);
    reveal_byteslit(b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n");
    ascii_is_utf8(tail);
    let prefix = match system {
        Some(s) => {
            valid_utf8_concat(sh,s);
            valid_utf8_concat(sh+s,se);
            sh+s+se
        },
        None => Seq::empty(),
    };
    valid_utf8_concat(prefix,uh);
    valid_utf8_concat(prefix+uh,user);
    valid_utf8_concat(prefix+uh+user,tail);
}

}
