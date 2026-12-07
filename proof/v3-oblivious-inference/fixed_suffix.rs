//! Select the suffix position while visiting all 65 possible offsets.
use super::{tokenizer,TokenizerError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
const PREFIX:&[u8;17]=b"<|im_start|>user\n";
const SUFFIX:&[u8;52]=b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n";

#[inline(never)]
fn place(buffer:&mut [u8;136],length:usize)
    requires length<=64,
    ensures forall|k:int| 0<=k<136 ==> #[trigger] final(buffer)@[k]==
        if 17+length<=k<69+length { SUFFIX@[k-17-length] } else { old(buffer)@[k] },
{
    let mut offset=0usize;
    while offset<65
        invariant offset<=65,length<=64,
            forall|k:int| 0<=k<136 ==> #[trigger] buffer@[k]==
                if length<offset && 17+length<=k<69+length {SUFFIX@[k-17-length]} else {old(buffer)@[k]},
        decreases 65-offset,
    {
        let mask=core::hint::black_box(0u8.wrapping_sub((offset==length) as u8));
        assert(mask==if offset==length {255u8} else {0u8});
        let start=17+offset;
        let ghost before=buffer@;
        let mut j=0usize;
        while j<52
            invariant j<=52,offset<65,start==17+offset,
                mask==if offset==length {255u8} else {0u8},
                forall|k:int| 0<=k<136 ==> #[trigger] buffer@[k]==
                    if offset==length && start<=k<start+j {SUFFIX@[k-start]} else {before[k]},
            decreases 52-j,
        {
            let at=start+j;
            let a=buffer[at];
            let b=SUFFIX[j];
            let v=a ^ ((a^b)&mask);
            assert(v==if mask==255u8 {b} else {a}) by(bit_vector)
                requires v==a^((a^b)&mask),mask==255u8 || mask==0u8;
            buffer[at]=v;
            j+=1;
        }
        offset+=1;
    }
}

pub(crate) fn format_into(user:&str,buffer:&mut [u8;136])->(out:Result<usize,TokenizerError>)
    ensures out.is_ok()==(user.spec_bytes().len()<=64),
        out matches Ok(n) ==> n<=133 && final(buffer)@.take(n as int)==tokenizer::format_bytes(None,user.spec_bytes()),
{
    let bytes=user.as_bytes();
    let length=bytes.len();
    if length>64 {return Err(TokenizerError::OutputTooSmall);}
    buffer[..17].copy_from_slice(PREFIX);
    let dest=&mut buffer[17..17+length];
    assert(dest.len()==bytes.len());
    dest.copy_from_slice(bytes);
    let ghost before=buffer@;
    place(buffer,length);
    let n=69+length;
    assert(before.take(17) =~= PREFIX@);
    assert(before.subrange(17,17+length as int) =~= user.spec_bytes());
    assert(buffer@.take(n as int) =~= PREFIX@+user.spec_bytes()+SUFFIX@);
    assert(tokenizer::format_bytes(None,user.spec_bytes()) =~= PREFIX@+user.spec_bytes()+SUFFIX@);
    Ok(n)
}
}
