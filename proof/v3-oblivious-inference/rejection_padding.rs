//! Select a valid local prompt for bounded reads and erase its IDs on rejection.
use super::{fixed_utf8, TokenizerError};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8;

verus! {
#[inline(never)]
pub(crate) fn select(buffer:&[u8;136],len:usize)->(out:(usize,bool))
    requires len<=64,
    ensures ({
        let user=buffer@.subrange(17,17+len as int);
        &&& out.1==utf8::valid_utf8(user)
        &&& out.0==if out.1 {len} else {0usize}
        &&& utf8::valid_utf8(buffer@.subrange(17,17+out.0 as int))
    }),
{
    let valid=fixed_utf8::valid(buffer,len);
    if !valid { assert(buffer@.subrange(17,17) =~= Seq::<u8>::empty()); }
    (if valid {len} else {0},valid)
}

#[inline(never)]
pub(crate) fn finish(ids:&mut [u32;261],valid:bool,result:Result<usize,TokenizerError>)
    ->(out:Result<usize,TokenizerError>)
    ensures out==(if valid {result} else {Err(TokenizerError::InvalidToken)}),
        forall|i:int| 0<=i<261 ==> #[trigger] final(ids)@[i]==if valid {old(ids)@[i]} else {0u32},
{
    let mask=core::hint::black_box(0u32.wrapping_sub(valid as u32));
    let mut i=0usize;
    while i<261
        invariant i<=261,mask==if valid {u32::MAX} else {0u32},
            forall|j:int| 0<=j<i ==> #[trigger] ids@[j]==if valid {old(ids)@[j]} else {0u32},
            forall|j:int| i<=j<261 ==> #[trigger] ids@[j]==old(ids)@[j],
        decreases 261-i,
    {
        let word=ids[i];
        let selected=word & mask;
        assert(selected==if valid {word} else {0u32}) by(bit_vector)
            requires selected==word & mask,mask==if valid {u32::MAX} else {0u32};
        ids[i]=selected;
        i+=1;
    }
    if valid {result} else {Err(TokenizerError::InvalidToken)}
}
}
